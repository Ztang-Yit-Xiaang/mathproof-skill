"""Verify a completed local pilot against trusted inputs, optionally check clean candidates.

Never run a stored shell command, replay a stored check, or use stored model text
as Lean. Only the trusted target and a validated menu choice can form a theorem.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import loop_pilot as pilot


def require(value, problem):
    if not value:
        raise ValueError(problem)


def source_for(record, answer, count, prefix=None):
    from mathproof_core import statement
    pilot.validate(answer, pilot.schema(count, False))
    polarity = answer["polarity"] if count else "claim"
    return (statement.target(record, polarity),
            statement.solution_prefix(record, polarity) + pilot.proof(answer, prefix).encode())


def verify_feedback(trial, interval, output, stage, ctx):
    """Check that feedback belongs to this worker, tactic and stage."""
    from mathproof_core import statement

    ledger = trial.ledger
    routes = [e for e in interval if e["kind"] == "failed_route"]
    if stage == 1:
        require(not routes and not ({"feedback", "source"} & output.keys()),
                "unexpected challenger feedback")
        return

    feedback = output["feedback"]
    if feedback["outcome"] == "clean":
        expected = dict(outcome="clean", detail="")
        if stage == 0:
            expected["partial"] = False
        require(not routes and pilot.encode(feedback) == pilot.encode(expected),
                "invalid clean proof feedback")
        return
    if feedback["outcome"] == "reused":
        draft = trial.outputs[0]
        require(stage == 2 and not routes and output["source"] == draft["source"]
                and draft["feedback"]["outcome"] == "failed"
                and feedback == dict(outcome="reused", detail=draft["feedback"]["detail"]),
                "wrong reused feedback")
        return

    require(feedback["outcome"] == "failed" and len(routes) == 1, "missing draft failure or revision failure")
    require(routes[0]["actor"]["context_id"] == ctx and routes[0]["claim"] == trial.claim,
            "wrong failed-route worker")
    route = routes[0]["data"]
    report = json.loads(ledger.get_artifact(route["report_hash"]))
    record = statement.load(ledger, trial.claim)
    header = statement.solution_prefix(record, "claim").decode()
    prefix = pilot.partial_route(trial.outputs) if stage == 2 and trial.arm != "restart" else None
    action = pilot.executed(output["answer"], output.get("choice"))
    expected_source = pilot.feedback_source(header, action, prefix)
    require(report["source_hash"] == route["artifact"] == pilot.digest(expected_source.encode()),
            "wrong failed draft or revision")
    result = dict(outcome="failed", report=report)
    expected = pilot.feedback(result)
    if stage == 0:
        expected["partial"] = pilot.unfinished(result)
    require(pilot.encode(feedback) == pilot.encode(expected), "incorrect partial feedback or revision report")


def receipt_data(trial, raw, events, seen):
    from mathproof_core import failed_routes, obligations

    ledger, claim = trial.ledger, trial.claim
    prior = []
    steps = []
    for event in events:
        if event["kind"] != "agent_run":
            continue
        item = event["data"]
        stage = len(steps)
        ctx = item["context_id"]
        require(ctx not in seen, "repeated context")
        seen.add(ctx)
        step = trial.next_step(dict(runs=steps, obligations=obligations.open_patches(ledger, prior, claim),
                                    failed_routes=failed_routes.active(ledger, prior, claim)))
        role = {"prove": "prover", "challenge": "challenger"}.get(step["action"])
        require(role and item["role"] == role and item["adapter"] == trial.name
                and item["model"] == trial.config["model"] and item["tools"] == [], "unexpected worker")
        require(ledger.get_artifact(item["prompt_hash"]) == step["prompt"].encode(), "prompt mismatch")
        steps.append({key: item[key] for key in ("context_id", "role", "outcome")})
        # A receipt closes its worker's interval. The worker has already
        # appended its findings before the runner writes this event.
        interval = events[len(prior):event["seq"]]
        prior = events[:event["seq"] + 1]
        if item["outcome"] == "timeout":
            continue
        output = ledger.get_artifact(item["transcript_ref"]).decode()
        parsed = trial.parse(output, 0 if item["outcome"] == "completed" else 1)
        require(parsed["outcome"] == item["outcome"], "inconsistent receipt")
        result = trial.outputs[-1]
        if item["outcome"] == "completed":
            require(result["ok"] and result["digest"] == trial.config["digest"], "model mismatch")
            pilot.validate(result["answer"], pilot.schema(len(trial.case["proof_steps"]), stage == 1))
            if not trial.case["proof_steps"]:
                request = trial.model_request(step["prompt"], item["model"], stage)
                require(result.get("request_hash") == pilot.digest(pilot.encode(request).encode()),
                        "formal generation settings mismatch")
                if stage != 1:
                    proofs = [e["data"] for e in interval if e["kind"] == "informal_proof"]
                    require(len(proofs) == 1 and proofs[0]["author_context"] == ctx
                            and all(proofs[0].get(k) == result[k] for k in ("source", "answer", "feedback")),
                            "formal proof feedback mismatch")
                if trial.arm in pilot.PARTIAL_ARMS:
                    choice = None
                    if stage == 2 and trial.arm in pilot.CHOICE_ARMS:
                        prefix = pilot.partial_route(trial.outputs)
                        if prefix is not None:
                            choice = pilot.decision(trial.arm, prefix, result["answer"]["route"],
                                                    trial.outputs[0]["feedback"]["detail"])
                    require(result.get("choice") == choice and
                            (stage == 1 or proofs[0].get("choice") == choice), "wrong tactic choice")
                    verify_feedback(trial, interval, result, stage, ctx)
    require(steps and steps == raw["status"]["steps"], "missing or inconsistent receipts")
    require(pilot.encode(trial.outputs) == pilot.encode(raw["outputs"]), "transcript mismatch")
    if not trial.case["proof_steps"]:
        # A prefix ending at the draft is not evidence that the trial ended.
        stops = [e for e in events if e["kind"] == "budget_stop"]
        require(len(stops) == 1 and stops[0] == events[-1] and stops[0]["claim"] == claim
                and raw["status"].get("outcome") == "stopped"
                and stops[0]["data"]["reason"] == raw["status"].get("reason")
                and stops[0]["data"]["budget"]["attempts_used"] == len(steps),
                "missing or inconsistent trial stop")


def verify_row(folder, case, target, arm, seed, config, row, seen):
    from mathproof_core import budget, obligations, replay, statement
    from mathproof_core.ledger import Ledger

    ledger = Ledger(folder / "ledger")
    trial = pilot.Trial(case, target, arm, seed, ledger, config)
    claim = trial.claim
    raw = json.loads((folder / "raw.json").read_bytes())
    require(ledger.verify().ok, "broken ledger")
    events = ledger.read()
    allowed = {"claim_created", "statement_frozen", "budget", "agent_run", "informal_proof",
               "informal_audit", "note", "failed_route", "budget_stop"}
    require(all(e["kind"] in allowed and e["claim"] in (None, claim) for e in events),
            "unexpected ledger entry")
    record = statement.build(claim, "pilot_target", target, config.get("preamble", ""))
    require(statement.load(ledger, claim) == record, "target mismatch")
    replayed = replay.verify_investigation(ledger.directory)
    status = raw["status"]
    require(replayed["ok"] and status["headline"] == replayed["statuses"][claim]["headline"],
            "ledger replay mismatch")
    receipt_data(trial, raw, events, seen)
    elapsed = row["seconds"]
    spent = sum(e["data"]["seconds"] for e in events if e["kind"] == "agent_run")
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and elapsed + 0.001 >= spent,
            "invalid duration")
    if not case["proof_steps"]:
        # The scheduler's clock covers the workers and sits inside the outer
        # trial clock. Retain honest late trials as misses, including on replay.
        stop = events[-1]["data"]
        used = stop.get("wall_floor")
        require(type(used) in (int, float) and 0 <= spent <= used <= elapsed + .001
                and (used <= pilot.WALL or not row["within_budget"])
                and pilot.encode(stop["budget"]) == pilot.encode(budget.state(ledger)),
                "inconsistent terminal budget")
        limits = [e["data"] for e in events if e["kind"] == "budget"]
        require(len(limits) == 1 and limits[0]["attempts"] == pilot.MAX_RUNS
                and limits[0]["wall_seconds"] == pilot.WALL, "invalid formal budget")
    patches = len(obligations.open_patches(ledger, events, claim))
    expected = pilot.summarize(trial, status, True, patches, row["seconds"])
    require(pilot.encode(expected) == pilot.encode(row), "row mismatch")
    # Even if a later worker stopped, a nominated draft must match its
    # original artifact. Never recover it from an unverified row alone.
    has_draft = row.get("draft") is not None or row.get("partial") is not None
    stages = (0, 2) if row["ok"] else (0,) if has_draft else ()
    for stage in stages:
        output = trial.outputs[stage]
        prefix = row.get("prefix") if stage == 2 else None
        action = pilot.executed(output["answer"], row.get("choice") if stage == 2 else None)
        decl, source = source_for(record, action, len(case["proof_steps"]), prefix)
        require(source == ledger.get_artifact(output["source"]), "different proof source")
        if stage == 2 and row["candidate"]:
            return decl, source
    return None


def verify(directory, cases_file, targets_file, scripts, project):
    meta = json.loads((directory / "manifest.json").read_bytes())
    data, props = cases_file.read_bytes(), targets_file.read_bytes()
    targets = json.loads(props)
    cases = pilot.inputs(data.decode().splitlines(), targets)
    config = {k: meta[k] for k in ("model", "digest")}
    require(meta == pilot.manifest(scripts, project, config, data, props, meta["seeds"], meta["campaign_seconds"]),
            "source, toolchain or input mismatch")
    jobs = pilot.design(cases, meta["seeds"])
    rows = json.loads((directory / "rows.json").read_bytes())
    require(len(rows) == len(jobs), "incomplete grid")
    seen, proofs = set(), {}
    for row, (case, seed, arm) in zip(rows, jobs):
        folder = directory / f"{case['id']}-{seed}-{arm}"
        proof = verify_row(folder, case, targets[case["id"]], arm, seed, config, row, seen)
        if proof:
            proofs[pilot.digest(proof[1])] = proof
    require(math.fsum(row["seconds"] for row in rows) <= meta["campaign_seconds"] + len(rows) * .001,
            "campaign over budget")
    return rows, proofs


def check(proofs, project, out):
    from mathproof_core import gate
    out.mkdir(parents=True, exist_ok=False)
    results = {}
    for sha, (decl, source) in proofs.items():
        start = time.monotonic()
        report = gate.run_checker(source, decl, project)
        result, reasons = gate.outcome(report, decl)
        results[sha] = dict(decl=decl, result=result, reasons=reasons, seconds=round(time.monotonic()-start, 3))
        pilot.save(out / f"{sha}.json", report)
        pilot.save(out / "results.json", results)
        print(sha, decl, result, flush=True)
    pilot.save(out / "results.json", results)
    return all(r["result"] == "pass" for r in results.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--cases", type=Path, required=True)
    parser.add_argument("--targets", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, default=pilot.HERE.parent)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--gate-out", type=Path, help="run the local checker into a new directory")
    args = parser.parse_args()
    scripts = args.runtime.resolve() / "skill" / "scripts"
    sys.path.insert(0, str(scripts))
    rows, proofs = verify(args.directory, args.cases, args.targets, scripts, args.project)
    print(f"{len(rows)} ledgers replayed, {len(proofs)} distinct final candidates", flush=True)
    if args.gate_out and not check(proofs, args.project, args.gate_out):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
