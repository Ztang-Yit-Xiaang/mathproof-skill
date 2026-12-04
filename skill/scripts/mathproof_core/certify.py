"""Re-run a counterexample's hypotheses and conclusion before recording a certificate."""

from __future__ import annotations

import json
import os
from fractions import Fraction
from pathlib import Path
from typing import Any

from .events import validate_event
from .ledger import Ledger
from .triage import TriageError, _run_check


class CertError(Exception):
    """A certificate could not establish a counterexample at its witness."""


def _check(spec: dict, witness: dict, events: list[dict], hypothesis: bool) -> tuple[dict, bytes | None]:
    method = spec.get("method")
    if method not in ("exact-rational", "interval", "lean") or (method == "lean" and not hypothesis):
        raise CertError("check method must be exact-rational or interval (lean for hypotheses only)")
    allowed = {"method", "step" if method == "lean" else "check"}
    if hypothesis:
        allowed |= {"hypothesis", "universal"}
    if set(spec) - allowed:
        raise CertError("unexpected check fields")
    result = {"method": method}
    if hypothesis:
        universal = spec.get("universal", False)
        if type(universal) is not bool or (universal and method != "lean"):
            raise CertError("a universal hypothesis needs a lean step check")
        result.update(hypothesis=spec["hypothesis"], universal=universal)
    if method == "lean":
        seq = spec.get("step")
        if type(seq) is not int or not any(
                e["seq"] == seq and e["kind"] == "check" and e["data"]["result"] == "pass"
                and e["data"]["polarity"] == "step" for e in events):
            raise CertError("lean hypothesis needs a passing step check of this claim")
        return result | {"step": seq}, None
    path = spec.get("check")
    if not isinstance(path, str) or not path:
        raise CertError("check must name a script")
    try:
        code = Path(path).read_bytes()
        mode = "exact" if method == "exact-rational" else "interval"
        response = _run_check(code, witness, mode, None, 60)
        fields = ("margin",) if mode == "exact" else ("lo", "hi")
        if set(response) != set(fields) or any(not isinstance(response[f], str) for f in fields):
            raise CertError(f"{mode} check must return {', '.join(fields)} as JSON strings")
        values = [Fraction(response[f]) for f in fields]
    except (OSError, ValueError, ZeroDivisionError, RecursionError, TriageError) as exc:
        raise CertError(f"could not evaluate check: {exc}") from exc
    if mode == "interval" and values[0] > values[1]:
        raise CertError("interval check needs lo <= hi")
    if hypothesis and values[0] <= 0:
        raise CertError(f"hypothesis fails at the witness: {spec['hypothesis']}")
    if not hypothesis and values[-1] > 0:
        raise CertError("conclusion does not fail at the witness")
    return result | response, code


def certify(ledger: Ledger, claim: str, cert_path: str | os.PathLike[str]) -> dict[str, Any]:
    """Validate and re-run every check before storing any scripts or certificate event."""
    events = [e for e in ledger.read() if isinstance(e, dict) and e.get("claim") == claim
              and not validate_event(e)]
    if not any(e["kind"] == "claim_created" for e in events):
        raise CertError(f"unknown claim: {claim}")
    try:
        body = json.loads(Path(cert_path).read_text(encoding="utf-8"))
    except (OSError, ValueError, RecursionError) as exc:
        raise CertError(f"could not read certificate JSON: {exc}") from exc
    required = {"witness", "hypothesis_checks", "conclusion_check"}
    if (not isinstance(body, dict) or not required <= set(body) or set(body) - required - {"trace"}
            or not isinstance(body["witness"], dict) or not isinstance(body["hypothesis_checks"], list)
            or not isinstance(body["conclusion_check"], dict)
            or ("trace" in body and not isinstance(body["trace"], dict))):
        raise CertError("certificate needs a witness object, hypothesis_checks list and conclusion_check object")
    active: list[str] = []
    for event in events:
        if event["kind"] != "assumption":
            continue
        text = event["data"]["text"]
        if not isinstance(text, str):
            continue
        if event["data"]["change"] == "remove":
            if text in active:
                active.remove(text)
        elif text not in active:
            active.append(text)
    checks = {}
    for spec in body["hypothesis_checks"]:
        text = spec.get("hypothesis") if isinstance(spec, dict) else None
        if not isinstance(text, str) or text not in active or text in checks:
            raise CertError("unknown or repeated hypothesis")
        checks[text] = spec
    if len(checks) != len(active):
        raise CertError("every active hypothesis must be addressed")
    hypothesis_checks, scripts = [], []
    for text in active:
        result, code = _check(checks[text], body["witness"], events, True)
        hypothesis_checks.append(result)
        if code is not None:
            scripts.append((result, code))
    conclusion_check, code = _check(body["conclusion_check"], body["witness"], events, False)
    scripts.append((conclusion_check, code))
    certificate = {"witness": body["witness"],
                   "method": "interval" if any(c["method"] == "interval" for c, _ in scripts) else "exact-rational",
                   "hypothesis_checks": hypothesis_checks, "conclusion_check": conclusion_check}
    if "trace" in body:
        certificate["trace"] = body["trace"]
    try:
        json.dumps(certificate, ensure_ascii=False, allow_nan=False).encode("utf-8")
    except (ValueError, RecursionError) as exc:
        raise CertError(f"certificate cannot be stored: {exc}") from exc
    for result, code in scripts:
        result["artifact"] = ledger.put_artifact(code)
    actor = {"context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
             "role": "gate", "kind": "runner"}
    return ledger.append("certificate", claim, {"certificate": certificate}, actor)
