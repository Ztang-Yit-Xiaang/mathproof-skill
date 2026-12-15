"""Advisory memory of failed Lean attempts. No result here is a proof check."""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import re
import shutil
import tempfile
import time

from . import lean_try
from .ledger import ArtifactCorrupt, Ledger
from .route_reduce import focus, reduce_failure


def _encode(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def _environment(project, source):
    """Identify the local project and its imported modules. Packages are identified by the lockfile."""
    parts = {"project": str(project), "lake": shutil.which("lake"),
             "toolchain": os.getenv("ELAN_TOOLCHAIN"), "path": os.getenv("LEAN_PATH")}
    driver = Path(lean_try.__file__)
    for path in (driver, driver.parent.parent / "lean_try.lean"):
        parts[path.name] = Ledger.artifact_hash(path.read_bytes())
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"):
        path = project / name
        parts[name] = Ledger.artifact_hash(path.read_bytes()) if path.is_file() else None
    # Follow project-local imports, including dependencies of dependencies. Never
    # include unrelated trial files from the same project in the attempt key.
    pending = [source]
    seen = set()
    while pending:
        for modules in re.findall(r"(?m)^[ \t]*(?:public |private |meta )*import[ \t]+([^\n]+)", pending.pop()):
            for name in modules.partition("--")[0].split():
                if name in seen or not re.fullmatch(r"[\w']+(\.[\w']+)*", name):
                    continue
                seen.add(name)
                stem = Path(*name.split("."))
                local = project / stem.with_suffix(".lean")
                built = project / ".lake/build/lib/lean" / stem.with_suffix(".olean")
                if local.is_file():
                    content = local.read_bytes()
                    parts[str(local)] = Ledger.artifact_hash(content)
                    pending.append(content.decode())
                if built.is_file():
                    parts[str(built)] = Ledger.artifact_hash(built.read_bytes())
    return parts


def _target(events, claim):
    created = next((e for e in events if e["claim"] == claim and e["kind"] == "claim_created"), None)
    if not created:
        raise ValueError(f"unknown claim: {claim}")
    return next((e["data"]["artifact"] for e in events
                 if e["claim"] == claim and e["kind"] == "statement_frozen"), created["hash"])


def _identity(events, claim, polarity, content, environment):
    if polarity not in ("claim", "negation"):
        raise ValueError("expected claim or negation")
    return {"target": _target(events, claim), "polarity": polarity,
            "artifact": Ledger.artifact_hash(content), "environment": Ledger.artifact_hash(_encode(environment))}


def _fingerprint(claim, data, report):
    # Timing and the location of the caller's copy have no bearing on a retry.
    fields = {k: data[k] for k in ("target", "polarity", "artifact", "environment")}
    for kind in ("goals", "errors"):
        fields[kind] = [{k: v for k, v in m.items() if k != "file"} for m in report[kind]]
    return Ledger.artifact_hash(_encode({"claim": claim, **fields}))


def _environment_error(report):
    if report["environment_error"]:
        return report["environment_error"]
    for error in report["errors"]:
        if re.search(r"unknown module prefix|(?:object )?file .* does not exist|failed to load module|"
                     r"failed to read file|out of memory|maximum heartbeats|timed out|deterministic timeout",
                     error["message"], re.IGNORECASE):
            return error["message"]
    return None


def _with_name(report, name):
    return {**report, "file": name, **{
        kind: [dict(m, file=name) for m in report[kind]] for kind in ("errors", "warnings", "goals")}}


def _store(ledger, source, report):
    digest = ledger.put_artifact(source)
    diagnostic = dict(_with_name(report, "Proof.lean"), source_hash=digest)
    return digest, ledger.put_artifact(_encode(diagnostic))


def _load(ledger, digest, report_hash):
    source = ledger.get_artifact(digest).decode()
    report = json.loads(ledger.get_artifact(report_hash))
    if report.pop("source_hash", None) != digest or _environment_error(report):
        raise ValueError("diagnostic does not match this source")
    if not (report["errors"] or report["goals"]):
        raise ValueError("expected a failing diagnostic")
    focus(report)
    return source, report


def _summary(event, report):
    data = event["data"]
    cause = " ".join(focus(report)[1].split())[:500]
    return {"seq": event["seq"], "cause": cause, **{key: data[key] for key in (
        "polarity", "target", "environment", "artifact", "fragment", "probes", "reduction", "fingerprint")}}


def read_failure(ledger, event, *, artifact=None):
    """Validate stored bytes before a route can suppress work or supply a fragment."""
    data = event["data"]
    try:
        source, report = _load(ledger, data["artifact"], data["report_hash"])
        steps = data["reductions"]
        if (data["polarity"] not in ("claim", "negation") or not isinstance(steps, list)
                or type(data["probes"]) is not int or data["probes"] < len(steps)
                or data["fingerprint"] != _fingerprint(event["claim"], data, report)):
            raise ValueError("inconsistent route")
        digest, stored = data["artifact"], data["report_hash"]
        fragment, diagnostic, mode = source, report, "original"
        for step in steps:
            digest, stored, mode = step["fragment"], step["fragment_report"], step["reduction"]
            smaller, reduced = _load(ledger, digest, stored)
            if mode not in ("line-deletion", "goal-example") or len(smaller.encode()) >= len(fragment.encode()):
                raise ValueError("invalid reduction sequence")
            if digest == artifact:
                diagnostic = reduced
            fragment = smaller
        if (digest, stored, mode) != (data["fragment"], data["fragment_report"], data["reduction"]):
            raise ValueError("fragment does not match the reduction sequence")
        return _summary(event, report), diagnostic, fragment
    except (OSError, ArtifactCorrupt, KeyError, TypeError, ValueError, IndexError, AttributeError) as error:
        raise ValueError(f"invalid failed route {event['seq']}: {error}") from None


def _history(ledger, events, claim):
    records = [e for e in events if e["claim"] == claim and e["kind"] == "failed_route"]
    if records and not ledger.verify().ok:
        raise ValueError("invalid ledger chain for failed routes")
    return records


def list_routes(ledger, claim, *, polarity=None):
    events = ledger.read()
    _target(events, claim)
    return [read_failure(ledger, e)[0] for e in _history(ledger, events, claim)
            if polarity is None or e["data"].get("polarity") == polarity]


def show_route(ledger, claim, seq):
    for event in _history(ledger, ledger.read(), claim):
        if event["seq"] == seq:
            route, _, source = read_failure(ledger, event)
            return {"route": route, "source": source}
    raise ValueError(f"no failed route {seq} for {claim}")


def active(ledger, events, claim):
    """Feedback since the current statement and the last passing whole-claim check."""
    records = _history(ledger, events, claim)
    if not records:
        return []
    target = _target(events, claim)
    cutoff = max((e["seq"] for e in events if e["claim"] == claim and e["kind"] == "check"
                  and e["data"]["polarity"] != "step" and e["data"]["result"] == "pass"), default=-1)
    return [dict(read_failure(ledger, e)[0], context_id=e["actor"]["context_id"])
            for e in records if e["seq"] > cutoff and e["data"].get("target") == target]


def _lookup(ledger, events, claim, identity):
    for event in reversed(_history(ledger, events, claim)):
        data = event["data"]
        if any(data.get(k) != identity[k] for k in ("target", "polarity", "environment")):
            continue
        artifact = identity["artifact"]
        steps = data.get("reductions")
        if not isinstance(steps, list) or not all(isinstance(s, dict) for s in steps):
            raise ValueError("invalid reduction sequence")
        if artifact == data.get("artifact") or any(s.get("fragment") == artifact for s in steps):
            return read_failure(ledger, event, artifact=artifact)
    return None


def unchanged(ledger, claim, route, project):
    """Optional preflight for policies which declare the exact artifact they plan to retry."""
    if not isinstance(route, dict) or set(route) != {"artifact", "polarity"} or not project:
        raise ValueError("a retry requires an artifact, polarity and project")
    events = ledger.read()
    content = ledger.get_artifact(route["artifact"])
    environment = _environment(Path(project).expanduser().resolve(), content.decode())
    identity = _identity(events, claim, route["polarity"], content, environment)
    prior = _lookup(ledger, events, claim, identity)
    return prior[0] if prior else None


def _result(outcome, report, route=None):
    return {"outcome": outcome, "seq": route["seq"] if route else None, "route": route, "report": report}


def try_route(ledger, claim, file, project, *, polarity="claim", timeout=300, max_probes=8):
    """Run once, then spend at most max_probes further calls reducing the same failure."""
    from . import budget

    if type(max_probes) is not int or max_probes < 0 or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("expected nonnegative max-probes and positive finite timeout")
    events = ledger.read()
    _target(events, claim)
    budget.refuse_if_exhausted(ledger)
    usage = budget.state(ledger)
    wall = (usage["budget"] or {}).get("wall_seconds")
    if wall is not None:
        timeout = min(timeout, wall - usage["seconds_used"])
    deadline = time.monotonic() + timeout
    project = Path(project).expanduser().resolve()
    try:
        content = Path(file).read_bytes()
        environment = _environment(project, content.decode())
        identity = _identity(events, claim, polarity, content, environment)
    except (OSError, UnicodeError) as error:
        return _result("environment-error", {"file": str(file), "backend": "file", "seconds": 0,
                       "errors": [], "warnings": [], "goals": [], "environment_error": str(error)})
    previous = _lookup(ledger, events, claim, identity)
    if previous:
        route, report, _ = previous
        return _result("reused", _with_name(report, str(file)), route)

    probes = 0
    stopped = False
    with tempfile.TemporaryDirectory(prefix="mps_route_") as tmp:
        path = Path(tmp) / "Proof.lean"
        path.write_bytes(content)
        report = lean_try.try_file(path, project, deadline - time.monotonic())
        error = _environment_error(report)
        if error:
            return _result("environment-error", _with_name(dict(report, environment_error=error), str(file)))
        if not (report["errors"] or report["goals"]):
            return _result("clean", _with_name(report, str(file)))
        # On first use Lake creates its lockfile before starting Lean.
        lock = project / "lake-manifest.json"
        if environment[lock.name] is None and lock.is_file():
            environment[lock.name] = Ledger.artifact_hash(lock.read_bytes())
            identity = _identity(events, claim, polarity, content, environment)

        seen = {}

        def probe(source):
            nonlocal probes, stopped
            remaining = deadline - time.monotonic()
            if stopped or probes >= max_probes or remaining <= 0:
                return None
            # A changed file can reduce to a previously tried example. Count
            # candidate requests against the limit even if none needs Lean.
            probes += 1
            raw = source.encode()
            key = Ledger.artifact_hash(raw)
            if key in seen:
                return seen[key]
            known = _lookup(ledger, events, claim, dict(identity, artifact=key))
            if known:
                return known[1]
            path.write_bytes(raw)
            trial = lean_try.try_file(path, project, remaining)
            stopped = bool(_environment_error(trial))
            seen[key] = trial
            return None if stopped else trial

        reductions = []
        if max_probes:
            for fragment, reduced, mode in reduce_failure(content.decode(), report, probe):
                digest, stored = _store(ledger, fragment.encode(), reduced)
                reductions.append({"fragment": digest, "fragment_report": stored, "reduction": mode})
    if identity != _identity(ledger.read(), claim, polarity, content, _environment(project, content.decode())):
        error = "project or target changed during Lean feedback, retry"
        return _result("environment-error", _with_name(dict(report, environment_error=error), str(file)))
    digest, report_hash = _store(ledger, content, report)
    original = {"fragment": digest, "fragment_report": report_hash, "reduction": "original"}
    data = {**identity, "probes": probes, "reductions": reductions, **(reductions[-1] if reductions else original),
            "fingerprint": _fingerprint(claim, identity, report),
            "report_hash": report_hash}
    actor = {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
             "role": "lean-try", "kind": "self-declared"}
    event = ledger.append("failed_route", claim, data, actor)
    return _result("failed", _with_name(report, str(file)), _summary(event, report))
