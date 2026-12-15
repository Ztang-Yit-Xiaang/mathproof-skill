"""Command-line interface for mathproof records and ledger management."""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Iterator, Sequence

from . import failed_routes, obligations
from .agent_runner import RunnerError, start as start_agent
from .budget import BudgetExhausted, refuse_if_exhausted, set_budget, state as budget_state, stop as stop_budget
from .certify import CertError, certify
from .events import validate_event
from .experiments import record_experiment, rerun_experiment, run_experiment
from .authority import load_authoritative
from .gate import EnvironmentFailure, record_check
from .ledger import Ledger
from .lean_try import try_file
from .judge import JudgeError, assemble, judge_case, plan, register_challenge, sandbox_works
from .replay import verify_investigation
from .packet import render_packet
from .report import _clean, render_report
from .scheduler import SchedulerError, run as run_loop
from .signature import SignatureError, payload as signature_payload, sign as sign_event, verify as verify_signatures
from .statement import NEGATION_SUFFIX, StatementError, load as load_statement, record_statement
from .status import derive_status
from .triage import TriageError, triage
from .witness import MODES, NoStatement, WitnessError, goal as witness_goal, record_binders, record_witness

GATED_KINDS = frozenset({
    "check",
    "statement_frozen",
    "witness",
    "binders",
    "challenge",
    "certificate",
    "signature",
})

# Kinds with their own route: creation, recovery, and runner-written records.
RESERVED_KINDS = frozenset({"claim_created", "ledger_recovery", "agent_run", "budget", "triage", "failed_route"})


def _actor() -> dict[str, str]:
    return {
        "context_id": os.environ.get("MATHPROOF_CONTEXT_ID", "unknown"),
        "role": "cli",
        "kind": "self-declared",
    }


def _fail(message: str) -> int:
    one_line = " ".join(str(message).splitlines()).strip()
    print(f"error: {one_line}", file=sys.stderr)
    return 1


def _require_initialized_ledger(directory: str | os.PathLike[str]) -> Ledger:
    ledger = Ledger(directory)
    if not ledger.events_path.exists():
        raise FileNotFoundError(f"Ledger not initialized at {ledger.events_path}")
    return ledger


def _cmd_init(args: argparse.Namespace) -> int:
    Ledger.init(args.dir)
    return 0


def _cmd_claim_add(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    ledger.append(
        kind="claim_created",
        claim=args.id,
        data={"text": args.text, "kind": args.kind},
        actor=_actor(),
    )
    return 0


def _cmd_event_add(args: argparse.Namespace) -> int:
    if args.kind in GATED_KINDS:
        return _fail(
            f"event kind '{args.kind}' cannot be added by hand; only verification gates may record it"
        )
    if args.kind in RESERVED_KINDS:
        return _fail(f"event kind '{args.kind}' cannot be added here; use its dedicated command")
    ledger = _require_initialized_ledger(args.dir)
    if args.claim is not None and not any(
            e.get("kind") == "claim_created" and e.get("claim") == args.claim for e in ledger.read()):
        return _fail(f"unknown claim: {args.claim}; add it with `claim add` first")
    try:
        parsed_data = json.loads(args.data)
    except Exception as exc:
        return _fail(f"invalid JSON for --data: {exc}")
    if not isinstance(parsed_data, dict):
        return _fail("--data must decode to a JSON object")

    if args.kind in ("informal_audit", "note"):
        obligations.validate_submission(ledger.read(), args.kind, args.claim, parsed_data)
    event = ledger.append(
        kind=args.kind,
        claim=args.claim,
        data=parsed_data,
        actor=_actor(),
    )
    if "proof_obligation_patches" in parsed_data and args.kind in ("informal_audit", "note"):
        for index in range(1, len(parsed_data["proof_obligation_patches"]) + 1):
            print(f"{event['hash']}:{index}")
    return 0


def _cmd_artifact_add(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    print(ledger.put_artifact(Path(args.file).read_bytes()))
    return 0


def _cmd_check(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    refuse_if_exhausted(ledger)
    try:
        event = record_check(ledger, args.claim, args.file, args.decl, args.polarity, args.project)
    except (EnvironmentFailure, OSError) as error:
        print(f"environment error, nothing recorded: {' '.join(str(error).splitlines())}", file=sys.stderr)
        return 2
    data = event["data"]
    print(json.dumps({"claim": args.claim, "seq": event["seq"], "result": data["result"], "type": data["type"],
                      "axioms": data["axioms"], "problems": data["problems"]}, ensure_ascii=False, indent=2))
    return 0 if data["result"] == "pass" else 1


def _cmd_obligations(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    events = ledger.read()
    if not any(e["claim"] == args.claim and e["kind"] == "claim_created" for e in events):
        return _fail(f"unknown claim: {args.claim}")
    pending = obligations.open_patches(ledger, events, args.claim)
    if args.json:
        print(json.dumps(pending, ensure_ascii=False, indent=2))
    else:
        for item in pending:
            print(_line(obligations.describe(item)))
    return 0


def _cmd_status(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    print(json.dumps(derive_status(ledger.read(), args.claim, {}), ensure_ascii=False, indent=2))
    return 0


def _cmd_witness_goal(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    try:
        report = witness_goal(ledger, args.claim, args.project)
    except NoStatement as error:
        return _fail(str(error))
    except WitnessError as error:
        print(f"environment error, nothing recorded: {' '.join(str(error).splitlines())}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(report["goal"])
        for binder in report["binders"]:
            print(f"{binder['name']} : {binder['type']} ({binder['binder']})")
    return 0


def _cmd_witness_check(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    refuse_if_exhausted(ledger)
    try:
        event = record_witness(ledger, args.claim, args.file, args.mode, args.project)
    except NoStatement as error:
        return _fail(str(error))
    except (WitnessError, OSError) as error:
        print(f"environment error, nothing recorded: {' '.join(str(error).splitlines())}", file=sys.stderr)
        return 2
    data = event["data"]
    print(json.dumps({"claim": args.claim, "seq": event["seq"], "mode": data["mode"], "decl": data["decl"],
                      "result": data["result"], "problem": data["problem"], "goal": data["goal"],
                      "axioms": data["axioms"]}, ensure_ascii=False, indent=2))
    return 0 if data["result"] == "pass" else 1


def _cmd_binders(args: argparse.Namespace) -> int:
    try:
        event = record_binders(_require_initialized_ledger(args.dir), args.claim, args.project)
    except NoStatement as error:
        return _fail(str(error))
    except (WitnessError, OSError) as error:
        print(f"environment error, nothing recorded: {' '.join(str(error).splitlines())}", file=sys.stderr)
        return 2
    binders = event["data"]["binders"]
    if args.json:
        print(json.dumps(binders, ensure_ascii=False, indent=2))
    else:
        for binder in binders:
            print(f"{binder['name']} : {binder['type']} ({binder['binder']})")
    return 0


def _cmd_certify(args: argparse.Namespace) -> int:
    try:
        event = certify(_require_initialized_ledger(args.dir), args.claim, args.file)
    except CertError as exc:
        return _fail(str(exc))
    print(json.dumps(event, ensure_ascii=False, indent=2))
    return 0


def _lean_diagnostics(report: dict) -> Iterator[str]:
    if report["environment_error"]:
        yield f"could not run: {report['environment_error']}"
    for message in report["errors"] + report["warnings"]:
        yield (f"{message['file']}:{message['line']}:{message['column']}: "
               f"{message['severity']}: {message['message']}")
    for goal in report["goals"]:
        yield f"{goal['file']}:{goal['line']}:{goal['column']}: goal:\n{goal['goal']}"


def _cmd_lean_try(args: argparse.Namespace) -> int:
    report = try_file(args.file, args.project, args.timeout)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        for diagnostic in _lean_diagnostics(report):
            print(diagnostic)
        if not report["environment_error"] and not report["errors"] and not report["goals"]:
            print("No errors or remaining goals.")
    if report["environment_error"]:
        return 2
    return 1 if report["errors"] or report["goals"] else 0


def _cmd_report(args: argparse.Namespace) -> int:
    print(render_report(_require_initialized_ledger(args.dir), args.claim))
    return 0


def _cmd_packet(args: argparse.Namespace) -> int:
    print(render_packet(_require_initialized_ledger(args.dir), args.claim))
    return 0


def _line(text: object) -> str:
    """One line of inert text, so a recorded value cannot pass as a line of this output."""
    return _clean(text).replace("\n", " ")


def _route_summary(route: dict) -> str:
    return _line(f"event {route['seq']} ({route['polarity']}): {route['cause']} "
                 f"[reduction={route['reduction']}, probes={route['probes']}, fragment={route['fragment']}]")


def _cmd_route_try(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    result = failed_routes.try_route(ledger, args.claim, args.file, args.project, polarity=args.polarity,
                                     timeout=args.timeout, max_probes=args.max_probes)
    outcome = result["outcome"]
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        summary = _route_summary(result["route"]) if result["route"] is not None else ""
        print(f"route {_line(outcome)}" + (f": {summary}" if summary else ""))
        for diagnostic in _lean_diagnostics(result["report"]):
            print(_line(diagnostic))
    return {"clean": 0, "failed": 1, "reused": 1, "environment-error": 2}[outcome]


def _cmd_route_list(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    routes = failed_routes.list_routes(ledger, args.claim, polarity=args.polarity)
    if args.json:
        print(json.dumps(routes, ensure_ascii=False, indent=2))
    elif not routes:
        print("No failed routes.")
    else:
        for route in routes:
            print(_route_summary(route))
    return 0


def _cmd_route_show(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    result = failed_routes.show_route(ledger, args.claim, args.event)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        sys.stdout.write(result["source"])
    return 0


def _cmd_verify(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    judged, judge_notes, violations, signed = None, None, [], None
    if args.signers and not args.authoritative:
        return _fail("--signers needs --authoritative: signatures count only on an authoritative verify")
    if args.authoritative:
        if not args.repo:
            return _fail("--authoritative needs --repo OWNER/NAME, the repository whose workflow judged it")
        # The person names the ledger. A path derived from the checkout would trust git metadata and
        # symlinks an agent can write, and could point at another ledger's anchors.
        if not args.ledger_path:
            return _fail("--authoritative needs --ledger-path PATH, this ledger's path in the repository "
                         "as the workflow was given it")
        path = args.ledger_path
        authority = load_authoritative(args.authoritative, args.repo, ledger, path)
        judged, violations = authority["judged"], authority["violations"]
        judge_notes = [f"authoritative: {note}" for note in authority["notes"]]
        for anchor in authority["anchors"]:
            judge_notes.append(f"authoritative: anchored head event {anchor['ledger_seq']} {anchor['ledger_head']} "
                              f"of {anchor['ledger_path']} ({anchor['source']})")
        if authority["anchors"]:
            judge_notes.append(f"authoritative: {len(judged)} judge results matched from {authority['newest']}, attested by {args.repo}")
        problems = [("anchor", v) for v in violations]
        if not authority["anchors"]:
            # Fail closed: asked for authority and found none, so this run cannot vouch for the ledger.
            problems.append(("no-anchor", f"no attested judge report anchors this ledger at {path!r}; the path must "
                                           "be repo-relative and spelled exactly as it was given to the workflow"))
        violations = problems
        if args.signers:
            try:
                signed, signature_notes = verify_signatures(ledger.read(), args.signers, ledger.directory)
            except SignatureError as error:
                return _fail(str(error))
            judge_notes += [f"signatures: {note}" for note in signature_notes]
            for entry in signed:
                judge_notes.append(f"signatures: {entry['identity']} signed the {entry['judgment']} at event "
                                   f"{entry['target_seq']} of {entry['claim']}")
        else:
            judge_notes.append("signatures: not checked (no --signers), so none counts")
    result = verify_investigation(args.dir, project=args.project, judged=judged, judge_notes=judge_notes,
                                  anchor_violations=violations, signed=signed)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        for difference in result["differences"]:
            if difference["kind"] in ("anchor", "no-anchor"):
                label = "ANCHOR VIOLATED" if difference["kind"] == "anchor" else "NO ANCHOR"
                print(f"{label}: {_line(difference['detail'])}")
                continue
            print(f"DIFFERENCE {_line(difference['claim'])} (event {difference['seq']}, {difference['kind']}): {_line(difference['detail'])}")
        for error in result["environment_errors"]:
            print(f"COULD NOT RE-RUN {_line(error['claim'])} (event {error['seq']}): {_line(error['detail'])}")
        for claim, status in result["statuses"].items():
            print(f"{_line(claim)}: {status['headline']}, {status['verdict']}")
        print(f"{'OK' if result['ok'] else 'NOT OK'}: {result['reruns']} checks re-run.")
        for note in result["notes"]:
            print(f"Note: {note}")
    if result["differences"]:
        return 1
    return 2 if result["environment_errors"] else 0


SIGN_SHOW_LIMIT = 20000


def _artifact_text(ledger: Ledger, digest: object) -> str:
    """An artifact's whole text for a person to read, cleaned of control characters. Raises ValueError
    if it cannot be shown in full, since nobody should sign what they could not read."""
    try:
        content = ledger.get_artifact(digest).decode("utf-8", "replace")
    except (OSError, ValueError) as error:
        raise ValueError(f"cannot show it: {error}") from None
    shown = _clean(content)
    if len(shown) > SIGN_SHOW_LIMIT:
        raise ValueError(f"it is {len(shown)} characters, too long to show here; read the artifact itself")
    return shown


def _cmd_sign(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    if ledger.verify().errors:
        return _fail("the ledger does not verify; fix it before signing anything in it")
    events = ledger.read()
    try:
        signed = signature_payload(events, args.event, args.identity)
    except SignatureError as error:
        return _fail(str(error))
    target = events[args.event]
    claim = signed["claim"]
    text = next(e["data"]["text"] for e in events if e.get("kind") == "claim_created" and e.get("claim") == claim
                and not validate_event(e))
    print(f"You are signing, as {args.identity}, the {signed['judgment']} at event {args.event} of {claim}.")
    print(f"Informal claim: {_line(text)}")
    data = target["data"]
    if signed["judgment"] == "statement":
        try:
            record = load_statement(ledger, claim)
        except StatementError as error:
            return _fail(str(error))
        print(f"Theorem name: {record['name']}")
        print("Preamble:\n" + (record["preamble"] or "(none)"))
        print("Proposition:\n" + record["prop"])
        print("Lean's type as the `statement` command recorded it. An agent can write this field; the judge's "
              f"report prints it independently: {_line(data.get('elaborated_type'))}")
    elif signed["judgment"] in ("fidelity", "informal_audit"):
        digest = data["statement_hash"] if signed["judgment"] == "fidelity" else data["proof_hash"]
        try:
            shown = _artifact_text(ledger, digest)
        except ValueError as error:
            return _fail(f"not signing: the text it judges cannot be shown in full ({error})")
        if signed["judgment"] == "fidelity":
            print(f"Judgment: {_line(data['class'])}, direction {_line(data['direction'])}, "
                  f"scope: {_line(data.get('scope_note') or 'none')}")
            covered = [e for e in events if e.get("kind") == "check" and e.get("claim") == claim
                       and isinstance(e.get("data"), dict) and e["data"].get("artifact") == digest]
            print("It covers every check of this file, now and later. Now: " + (", ".join(
                f"event {e['seq']} ({_line(e['data'].get('target_decl'))}, {_line(e['data'].get('polarity'))}, "
                f"{_line(e['data'].get('result'))})" for e in covered) or "none"))
            print("The Lean file it judges:\n" + shown)
        else:
            print(f"Audit result: {_line(data['result'])}, auditor: {_line(data['auditor'])}")
            print("The proof it audits:\n" + shown)
    elif signed["judgment"] == "retraction":
        subject = signed["subject"]
        removed = events[subject["target_seq"]]
        print(f"Reason given: {_line(data['reason'])}")
        print(f"It removes event {subject['target_seq']}, a {subject['target_kind']} written by "
              f"{_line(json.dumps(removed.get('actor'), sort_keys=True))}:")
        print(_line(json.dumps(removed["data"], ensure_ascii=False, sort_keys=True)))
        print("(A retraction only withdraws evidence for the claim. It has no effect on a failure, a judge's rejection, a "
              "check that conflicts with one of the other polarity, a fidelity judgment other than faithful, a flaw or "
              "the proof it was found in, an experiment with violations, an assumption, or a waiver.)")
    else:
        print("What it records: " + _line(json.dumps(data, ensure_ascii=False, sort_keys=True)))
    # A check against signing the wrong thing by mistake. It is not a security control: only the key's
    # passphrase is, and `sign` never signs through an ssh-agent.
    try:
        with open("/dev/tty", "r+", encoding="utf-8") as tty:
            tty.write(f"Type the claim id ({claim}) to sign, or anything else to stop: ")
            tty.flush()
            answer = tty.readline().strip()
    except OSError:
        return _fail("signing needs a terminal; run it yourself, not from an agent session")
    if answer != claim:
        return _fail("not signed")
    try:
        event = sign_event(ledger, args.event, args.key, args.identity, _actor())
    except SignatureError as error:
        return _fail(str(error))
    print(f"signed: event {event['seq']}")
    return 0


def _cmd_challenge_file(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    if not any(e.get("kind") == "claim_created" and e.get("claim") == args.claim for e in ledger.read()):
        return _fail(f"no claim {args.claim} in this ledger")
    if any(e.get("kind") == "statement_frozen" and e.get("claim") == args.claim for e in ledger.read()):
        return _fail(f"{args.claim} has a frozen statement; its Challenge is generated from it")
    digest = register_challenge(ledger, args.claim, args.polarity, Path(args.file).read_bytes())
    print(digest)
    return 0


def _cmd_statement(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    try:
        prop = Path(args.prop_file).read_text(encoding="utf-8")
        preamble = Path(args.preamble_file).read_text(encoding="utf-8") if args.preamble_file else ""
    except (OSError, UnicodeDecodeError) as error:
        return _fail(f"cannot read the statement: {error}")
    try:
        event, binding = record_statement(ledger, args.claim, args.name, prop, preamble, args.revises,
                                        args.project, _actor())
    except StatementError as error:
        return _fail(str(error))
    data = event["data"]
    print(json.dumps({"claim": args.claim, "seq": event["seq"], "statement": data["artifact"],
                      "challenge": data["challenge_hash"], "claim_theorem": args.name,
                      "negation_theorem": args.name + NEGATION_SUFFIX,
                      "elaborated_type": binding["type"],
                      "defined_in_statement": binding["defined_in_statement"]}, ensure_ascii=False, indent=2))
    if binding["defined_in_statement"]:
        print("Check these: the statement uses them, and they are defined in it, not taken from Mathlib.",
              file=sys.stderr)
    return 0


def _write_json(path: str, value: object) -> None:
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _cmd_judge_plan(args: argparse.Namespace) -> int:
    try:
        planned = plan(args.dir)
    except JudgeError as error:
        return _fail(str(error))
    _write_json(args.out, planned)
    print(json.dumps(list(range(len(planned["jobs"])))))
    return 0


def _cmd_judge_case(args: argparse.Namespace) -> int:
    """Authoritative CI only: the comparator's sandbox needs Linux bwrap."""
    if not sandbox_works():
        return _fail("bwrap cannot create a sandbox here; the judge runs only in the authoritative CI job")
    try:
        case = judge_case(args.dir, args.index, Path(args.project))
    except JudgeError as error:
        return _fail(str(error))
    _write_json(args.out, case)
    print(f"{case['claim']} event {case['seq']} ({case['polarity']}): {case['result']} in {case['seconds']}s")
    return 0


def _cmd_judge_assemble(args: argparse.Namespace) -> int:
    try:
        report = assemble(args.dir, args.cases)
    except JudgeError as error:
        return _fail(str(error))
    _write_json(args.out, report)
    for result in report["results"]:
        print(f"{result['claim']} event {result['seq']} ({result['polarity']}): {result['result']}")
    for note in report["notes"]:
        print(f"Note: {note}")
    return 0


def _cmd_agent_run(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    try:
        prompt = Path(args.prompt_file).read_text(encoding="utf-8") if args.prompt_file else args.prompt
    except (OSError, UnicodeDecodeError) as error:
        _fail(f"cannot read prompt file: {error}")
        return 2
    try:
        record = start_agent(ledger, prompt, args.role, tools=tuple(filter(None, args.tools.split(","))),
                             adapter=args.adapter, model=args.model, claim=args.claim, timeout=args.timeout)
    except RunnerError as error:
        _fail(str(error))
        return 2
    if args.json:
        print(json.dumps(record, ensure_ascii=False, indent=2))
    else:
        print(f"{record['context_id']}: {record['outcome']} in {record['seconds']}s")
    return 0 if record["outcome"] == "completed" else 1


def _cmd_loop(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    try:
        result = run_loop(ledger, args.claim, runner=start_agent, adapter=args.adapter, project=args.project,
                          model=args.model, timeout=args.timeout)
    except SchedulerError as error:
        return _fail(str(error))
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        for key in ("outcome", "reason", "headline"):
            print(f"{key}: {_line(result[key])}")
        print(f"steps: {', '.join(_line(s['role']) for s in result['steps'])}")
        for audit in result["audits"]:
            print(f"audit: {_line(audit['label'])} ({_line(audit['result'])})")
        if result["outcome"] != "stopped":
            print(f"verdict: {_line(result['verdict'])}")
            print(f"Lean: {_line(result['lean_status'])}")
        for item in result["open_items"]:
            print(_line(item))
    return 0


def _cmd_budget_set(args: argparse.Namespace) -> int:
    set_budget(_require_initialized_ledger(args.dir), args.attempts, args.wall_seconds,
               args.stop_after_no_progress, args.progress_metric)
    return 0


def _cmd_budget_show(args: argparse.Namespace) -> int:
    snapshot = budget_state(_require_initialized_ledger(args.dir))
    if args.json:
        print(json.dumps(snapshot, ensure_ascii=False, indent=2))
    else:
        print(f"Budget ({snapshot['enforced']}): {json.dumps(snapshot, ensure_ascii=False)}")
    return 0


def _cmd_budget_stop(args: argparse.Namespace) -> int:
    result = stop_budget(_require_initialized_ledger(args.dir), args.reason)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(f"Stopped {len(result['claims'])} claims; early: {result['early']}")
        for items in result["open_items"].values():
            for item in items:
                print(_line(item))
    return 0


def _cmd_experiment_run(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    refuse_if_exhausted(ledger)
    try:
        params = json.loads(args.params)
    except Exception as exc:
        return _fail(f"invalid JSON for --params: {exc}")
    if not isinstance(params, dict):
        return _fail("--params must decode to a JSON object")
    if not Path(args.code).is_file():
        return _fail(f"no such code file: {args.code}")
    record = run_experiment(
        args.code,
        language=args.lang,
        seed=args.seed,
        params=params,
        timeout_s=args.timeout,
        memory_mb=args.memory_mb,
    )
    try:
        event = record_experiment(ledger, args.claim, args.code, record, _actor())
    except ValueError as exc:
        return _fail(str(exc))
    print(json.dumps(event, ensure_ascii=False, indent=2))
    return 0


def _cmd_experiment_rerun(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    events = ledger.read()
    matching = [e for e in events if e.get("seq") == args.seq]
    if not matching:
        return _fail(f"no event with seq {args.seq}")
    event = matching[0]
    if event.get("kind") != "experiment":
        return _fail(f"event {args.seq} is not an experiment event")
    diffs = rerun_experiment(ledger, event)
    for d in diffs:
        print(d)
    return 0 if not diffs else 1


def _cmd_experiment_triage(args: argparse.Namespace) -> int:
    ledger = _require_initialized_ledger(args.dir)
    try:
        results = triage(ledger, args.event, args.check, violation_index=args.violation,
                         require_exact=args.require_exact, timeout=args.timeout)
    except TriageError as exc:
        _fail(str(exc))
        return 2
    if args.json:
        print(json.dumps(results, ensure_ascii=False, indent=2))
    else:
        for result in results:
            print(f"violation {result['violation_index']}: {result['classification']} ({result['method']})")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="mathproof", description="Mathproof records CLI.")
    subparsers = parser.add_subparsers(dest="command", required=True)

    from . import doctor
    doctor.add_parser(subparsers)

    lean = subparsers.add_parser("lean", help="Lean proof feedback without recording a check.")
    lean_sub = lean.add_subparsers(dest="lean_command", required=True)
    lean_try = lean_sub.add_parser(
        "try", help="Report errors and remaining goals in a Lean file.",
        description="Try a Lean file. Exit: 0 clean, 1 errors or goals, 2 could not run.")
    lean_try.add_argument("file", metavar="FILE", help="Lean file.")
    lean_try.add_argument("--project", metavar="DIR", help="Lean project to run in.")
    lean_try.add_argument("--timeout", type=float, default=300, metavar="S", help="Timeout in seconds.")
    lean_try.add_argument("--json", action="store_true", help="Print a JSON report.")
    lean_try.set_defaults(handler=_cmd_lean_try)

    # route try | list | show
    route = subparsers.add_parser("route", help="Record and inspect failed Lean attempts without changing claim status.")
    route_sub = route.add_subparsers(dest="route_command", required=True)
    route_try = route_sub.add_parser(
        "try", help="Try a Lean file and save a fragment on failure.",
        description="Try a Lean file. Exit codes are 0 for clean, 1 for failed or reused, "
                    "2 for an environment error and 3 for an exhausted budget.")
    route_list = route_sub.add_parser("list", help="List failed routes for a claim.")
    route_show = route_sub.add_parser("show", help="Print the Lean fragment from a failed route.")
    for command, handler in ((route_try, _cmd_route_try), (route_list, _cmd_route_list), (route_show, _cmd_route_show)):
        command.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
        command.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
        command.add_argument("--json", action="store_true", help="Print the full result as JSON.")
        command.set_defaults(handler=handler)
    route_try.add_argument("file", metavar="FILE", help="Lean file.")
    route_try.add_argument("--project", required=True, metavar="DIR", help="Lean project to run in.")
    route_try.add_argument("--polarity", choices=("claim", "negation"), default="claim",
                           help="Attempt the claim (default) or its negation.")
    route_try.add_argument("--timeout", type=float, default=300, metavar="S", help="Timeout in seconds (default 300).")
    route_try.add_argument("--max-probes", type=int, default=8, metavar="N", help="Limit reduction probes (default 8).")
    route_list.add_argument("--polarity", choices=("claim", "negation"), help="Filter by polarity (default both).")
    route_show.add_argument("--event", required=True, type=int, metavar="SEQ", help="Failed route event number.")

    # init DIR
    init_parser = subparsers.add_parser("init", help="Initialize a new ledger directory.")
    init_parser.add_argument("dir", metavar="DIR", help="Ledger directory path.")
    init_parser.set_defaults(handler=_cmd_init)

    # claim ...
    claim_parser = subparsers.add_parser("claim", help="Manage claims.")
    claim_sub = claim_parser.add_subparsers(dest="claim_command", required=True)

    claim_add = claim_sub.add_parser("add", help="Create a new claim in the ledger.")
    claim_add.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    claim_add.add_argument("--id", required=True, metavar="INV/CLAIM", help="Claim identifier (INV/CLAIM).")
    claim_add.add_argument("--text", required=True, metavar="T", help="Claim statement text.")
    claim_add.add_argument("--kind", required=True, metavar="K", help="Claim kind (e.g., theorem, lemma).")
    claim_add.set_defaults(handler=_cmd_claim_add)

    # event ...
    event_parser = subparsers.add_parser("event", help="Manage ledger events.")
    event_sub = event_parser.add_subparsers(dest="event_command", required=True)

    event_add = event_sub.add_parser(
        "add",
        help="Append an event to the ledger.",
        description=(
            "Append an event to the ledger. Note: gated kinds (check, statement_frozen, "
            "witness, binders, challenge, certificate, signature) cannot be added by hand because only "
            "verification gates may record them."
        ),
        epilog=(
            "Gated event kinds (check, statement_frozen, witness, binders, challenge, certificate, signature) "
            "cannot be added by hand because only verification gates may record them."
        ),
    )
    event_add.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    event_add.add_argument("--claim", default=None, metavar="ID", help="Optional claim identifier.")
    event_add.add_argument(
        "--kind",
        required=True,
        metavar="K",
        help=(
            "Event kind. Kinds check, statement_frozen, witness, binders, challenge, certificate, signature "
            "cannot be added by hand because only verification gates may record them."
        ),
    )
    event_add.add_argument("--data", required=True, metavar="JSON", help="Event payload as a JSON object.")
    event_add.set_defaults(handler=_cmd_event_add)

    # artifact add
    artifact_parser = subparsers.add_parser("artifact", help="Manage stored files.")
    artifact_sub = artifact_parser.add_subparsers(dest="artifact_command", required=True)
    artifact_add = artifact_sub.add_parser("add", help="Store a file and print its hash.")
    artifact_add.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    artifact_add.add_argument("file", metavar="FILE", help="File to store.")
    artifact_add.set_defaults(handler=_cmd_artifact_add)

    # check
    check = subparsers.add_parser(
        "check", help="Run the Lean checker on a file and record the result.",
        description="Run the Lean checker on a file and record the result. Exit: 0 pass, 1 fail, 2 could not run, 3 budget exhausted.")
    check.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    check.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    check.add_argument("--decl", required=True, metavar="NAME", help="Exact full name of the theorem.")
    check.add_argument("--polarity", required=True, choices=("claim", "negation", "step"),
                       help="Whether the theorem is exactly the claim, exactly its negation, or only a step.")
    check.add_argument("--project", required=True, metavar="DIR", help="Lean project with Mathlib.")
    check.add_argument("file", metavar="FILE", help="Lean file.")
    check.set_defaults(handler=_cmd_check)

    # witness goal | check
    witness = subparsers.add_parser("witness", help="Generate and check a frozen statement's satisfiability goal.")
    witness_sub = witness.add_subparsers(dest="witness_command", required=True)
    for name, handler in (("goal", _cmd_witness_goal), ("check", _cmd_witness_check)):
        command = witness_sub.add_parser(name, help=f"{name.capitalize()} a satisfiability witness.")
        command.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
        command.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
        command.add_argument("--project", required=True, metavar="DIR", help="Lean project with Mathlib.")
        if name == "goal":
            command.add_argument("--json", action="store_true", help="Print the goal and binders as JSON.")
        else:
            command.add_argument("--mode", required=True, choices=MODES, help="Prove the goal or its negation.")
            command.add_argument("file", metavar="FILE", help="Lean witness file.")
        command.set_defaults(handler=handler)

    # binders
    binders = subparsers.add_parser("binders", help="Record a frozen statement's binders for assumption matching.",
                                   description="Record binders. Exit: 0 recorded, 1 no statement, 2 could not run.")
    binders.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    binders.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    binders.add_argument("--project", required=True, metavar="DIR", help="Lean project with Mathlib.")
    binders.add_argument("--json", action="store_true", help="Print the binders as JSON.")
    binders.set_defaults(handler=_cmd_binders)

    # certify
    certificate = subparsers.add_parser("certify", help="Re-run and record a counterexample certificate.")
    certificate.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    certificate.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    certificate.add_argument("file", metavar="FILE", help="Certificate JSON file.")
    certificate.set_defaults(handler=_cmd_certify)

    # status, report
    for name, handler, text in (("status", _cmd_status, "Print a claim's derived status as JSON."),
                                ("obligations", _cmd_obligations, "List unresolved proof obligations."),
                                ("report", _cmd_report, "Print a claim's report as Markdown."),
                                ("packet", _cmd_packet, "Print a claim's review packet for a person, as Markdown.")):
        command = subparsers.add_parser(name, help=text)
        command.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
        command.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
        if name == "obligations":
            command.add_argument("--json", action="store_true", help="Include statement and proof hashes.")
        command.set_defaults(handler=handler)

    # verify
    verify = subparsers.add_parser(
        "verify", help="Check the ledger and re-run every check.",
        description="Check the ledger and re-run every check. Exit: 0 clean, 1 a difference, 2 could not re-run.")
    verify.add_argument("dir", metavar="DIR", help="Ledger directory path.")
    verify.add_argument("--project", metavar="DIR", help="Use this Lean project, not the recorded one.")
    verify.add_argument("--json", action="store_true", help="Print a JSON report.")
    verify.add_argument("--authoritative", metavar="REPORT",
                        help="An attested judge report from the authoritative workflow, or `latest` to fetch "
                             "every attested report for this ledger; the ledger must extend each one.")
    verify.add_argument("--ledger-path", metavar="PATH",
                        help="This ledger's path in the repository, as the workflow was given it. "
                             "Required with --authoritative.")
    verify.add_argument("--repo", metavar="OWNER/NAME", help="The repository whose workflow must have attested it.")
    verify.add_argument("--signers", metavar="FILE",
                        help="An ssh-keygen allowed-signers file kept outside the ledger. With --authoritative, "
                             "signatures that verify against it count.")
    verify.set_defaults(handler=_cmd_verify)

    # statement
    statement = subparsers.add_parser(
        "statement", help="Freeze a claim's formal statement; its comparator Challenge is generated from it.",
        description="Freeze a claim's formal statement, once. The Challenge holds `NAME : (PROP)` and "
                    "`NAME_negation : ¬ (PROP)`, and Lean checks that the second is exactly the negation of "
                    "the first. A revision is a new claim with --revises OLD; the old claim keeps its record.")
    statement.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    statement.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    statement.add_argument("--name", required=True, metavar="NAME", help="Theorem name, a plain identifier.")
    statement.add_argument("--prop-file", required=True, metavar="FILE", help="The proposition, as Lean text.")
    statement.add_argument("--preamble-file", metavar="FILE", help="Local definitions and `open`s, as Lean text.")
    statement.add_argument("--revises", metavar="ID", help="The claim whose statement this one revises.")
    statement.add_argument("--project", required=True, metavar="DIR",
                           help="Lean project the Challenge must compile in before it is recorded.")
    statement.set_defaults(handler=_cmd_statement)

    # sign
    sign = subparsers.add_parser(
        "sign", help="Sign a judgment (statement, fidelity, informal audit, cost audit, waiver, retraction) with your SSH key.",
        description="Shows what you are signing, asks you to type the claim id on the terminal, and signs with "
                    "`ssh-keygen -Y sign`. Use a key with a passphrase that agent sessions do not hold, and do not "
                    "load it into an ssh-agent they can reach (DEC-008).")
    sign.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    sign.add_argument("--event", required=True, type=int, metavar="SEQ", help="The event to sign.")
    sign.add_argument("--key", required=True, metavar="FILE", help="Your private SSH signing key.")
    sign.add_argument("--identity", required=True, metavar="ID",
                      help="Your identity as it appears in the allowed-signers file.")
    sign.set_defaults(handler=_cmd_sign)

    # challenge-file
    challenge_file = subparsers.add_parser(
        "challenge-file", help="Register a hand-written comparator Challenge for a claim with no frozen statement.")
    challenge_file.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    challenge_file.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    challenge_file.add_argument("--polarity", required=True, choices=("claim", "negation"),
                                help="Whether the file states the claim or exactly its negation.")
    challenge_file.add_argument("file", metavar="FILE", help="Lean file with the statement, proved by sorry.")
    challenge_file.set_defaults(handler=_cmd_challenge_file)

    # judge plan | case | assemble (authoritative workflow only)
    judge_parser = subparsers.add_parser("judge", help="Authoritative workflow only: the comparator judge's stages.")
    judge_sub = judge_parser.add_subparsers(dest="judge_command", required=True)
    judge_plan = judge_sub.add_parser("plan", help="List the jobs; prints their indices as JSON.")
    judge_plan.add_argument("dir", metavar="DIR", help="Ledger directory path.")
    judge_plan.add_argument("--out", required=True, metavar="FILE", help="Where to write the plan.")
    judge_plan.set_defaults(handler=_cmd_judge_plan)
    judge_case_parser = judge_sub.add_parser("case", help="Judge one job on this runner.")
    judge_case_parser.add_argument("dir", metavar="DIR", help="Ledger directory path.")
    judge_case_parser.add_argument("--index", required=True, type=int, metavar="N", help="Job index from the plan.")
    judge_case_parser.add_argument("--project", required=True, metavar="DIR", help="New directory for the Lake project.")
    judge_case_parser.add_argument("--out", required=True, metavar="FILE", help="Where to write the case result.")
    judge_case_parser.set_defaults(handler=_cmd_judge_case)
    judge_assemble = judge_sub.add_parser("assemble", help="Build the report from case results; runs no Lean.")
    judge_assemble.add_argument("dir", metavar="DIR", help="Ledger directory path.")
    judge_assemble.add_argument("--cases", required=True, metavar="DIR", help="Directory of case-N.json files.")
    judge_assemble.add_argument("--out", required=True, metavar="FILE", help="Where to write the report.")
    judge_assemble.set_defaults(handler=_cmd_judge_assemble)

    # agent run
    agent_parser = subparsers.add_parser("agent", help="Run agents in fresh contexts.")
    agent_sub = agent_parser.add_subparsers(dest="agent_command", required=True)
    agent_run = agent_sub.add_parser("run", help="Run an agent and record its session without status authority.")
    agent_run.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    agent_run.add_argument("--role", required=True, metavar="R", help="Agent role.")
    prompt = agent_run.add_mutually_exclusive_group(required=True)
    prompt.add_argument("--prompt", metavar="TEXT", help="Prompt text.")
    prompt.add_argument("--prompt-file", metavar="FILE", help="UTF-8 prompt file.")
    agent_run.add_argument("--tools", default="", metavar="LIST", help="Comma-separated tool names.")
    agent_run.add_argument("--model", metavar="M", help="Requested model.")
    agent_run.add_argument("--adapter", default="claude", metavar="NAME", help="Agent CLI adapter.")
    agent_run.add_argument("--claim", metavar="C", help="Optional claim identifier.")
    agent_run.add_argument("--timeout", type=float, default=600, metavar="S", help="Timeout in seconds.")
    agent_run.add_argument("--json", action="store_true", help="Print the run record as JSON.")
    agent_run.set_defaults(handler=_cmd_agent_run)

    # loop
    loop = subparsers.add_parser("loop", help="Alternate a prover and challenger within an investigation budget.")
    loop.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    loop.add_argument("--claim", required=True, metavar="ID", help="Claim identifier.")
    loop.add_argument("--adapter", default="claude", metavar="NAME", help="Agent CLI adapter.")
    loop.add_argument("--project", metavar="DIR", help="Lean project to name in agent prompts.")
    loop.add_argument("--model", metavar="M", help="Requested model.")
    loop.add_argument("--timeout", type=float, default=600, metavar="S", help="Timeout per run in seconds.")
    loop.add_argument("--json", action="store_true", help="Print the loop result as JSON.")
    loop.set_defaults(handler=_cmd_loop)

    # budget set | show | stop
    budget_parser = subparsers.add_parser("budget", help="Set, inspect, or stop an investigation budget.")
    budget_sub = budget_parser.add_subparsers(dest="budget_command", required=True)
    budget_set = budget_sub.add_parser("set", help="Record the investigation's budget.")
    budget_set.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    budget_set.add_argument("--attempts", required=True, type=int, metavar="N")
    budget_set.add_argument("--wall-seconds", type=float, metavar="S")
    budget_set.add_argument("--stop-after-no-progress", type=int, metavar="K")
    budget_set.add_argument("--progress-metric", default="a new passing check", metavar="TEXT")
    budget_set.set_defaults(handler=_cmd_budget_set)
    budget_show = budget_sub.add_parser("show", help="Show usage and the enforcement label.")
    budget_show.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    budget_show.add_argument("--json", action="store_true", help="Print the budget state as JSON.")
    budget_show.set_defaults(handler=_cmd_budget_show)
    budget_stop = budget_sub.add_parser("stop", help="Record a stop on every open claim.")
    budget_stop.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    budget_stop.add_argument("--reason", required=True, metavar="R")
    budget_stop.add_argument("--json", action="store_true", help="Print the stop summary as JSON.")
    budget_stop.set_defaults(handler=_cmd_budget_stop)

    # experiment ...
    experiment_parser = subparsers.add_parser("experiment", help="Run and re-run experiments.")
    experiment_sub = experiment_parser.add_subparsers(dest="experiment_command", required=True)

    exp_run = experiment_sub.add_parser("run", help="Run an experiment and record the event.")
    exp_run.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    exp_run.add_argument("--claim", required=True, metavar="C", help="Claim identifier.")
    exp_run.add_argument("--code", required=True, metavar="FILE", help="Experiment program file.")
    exp_run.add_argument("--lang", required=True, choices=("python", "r"), help="Experiment language.")
    exp_run.add_argument("--seed", type=int, default=0, metavar="N", help="Integer seed.")
    exp_run.add_argument("--params", default="{}", metavar="JSON", help="Parameters as JSON object.")
    exp_run.add_argument("--timeout", type=float, default=60, metavar="S", help="Timeout in seconds.")
    exp_run.add_argument("--memory-mb", type=int, default=2048, metavar="M", help="Memory limit in MB.")
    exp_run.set_defaults(handler=_cmd_experiment_run)

    exp_rerun = experiment_sub.add_parser("rerun", help="Re-run a recorded experiment event.")
    exp_rerun.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    exp_rerun.add_argument("--seq", required=True, type=int, metavar="N", help="Event sequence number.")
    exp_rerun.set_defaults(handler=_cmd_experiment_rerun)

    exp_triage = experiment_sub.add_parser("triage", help="Re-evaluate recorded violations at higher precision.")
    exp_triage.add_argument("--dir", required=True, metavar="DIR", help="Ledger directory path.")
    exp_triage.add_argument("--event", required=True, type=int, metavar="SEQ", help="Experiment event sequence number.")
    exp_triage.add_argument("--check", required=True, metavar="FILE", help="Python check script.")
    exp_triage.add_argument("--violation", type=int, metavar="I", help="Check only this violation index.")
    exp_triage.add_argument("--require-exact", action="store_true", help="Require an exact arithmetic result.")
    exp_triage.add_argument("--timeout", type=float, default=60, metavar="S", help="Timeout per check in seconds.")
    exp_triage.add_argument("--json", action="store_true", help="Print triage results as JSON.")
    exp_triage.set_defaults(handler=_cmd_experiment_triage)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
        handler = getattr(args, "handler", None)
        if handler is None:
            parser.print_help(sys.stderr)
            return 2
        return int(handler(args))
    except SystemExit as exc:
        code = exc.code
        if code is None:
            return 0
        if isinstance(code, int):
            return code
        return _fail(str(code))
    except BudgetExhausted as exc:
        _fail(str(exc))
        return 3
    except Exception as exc:
        return _fail(str(exc))
