"""Paired, bounded formal proof attempts on pinned miniF2F-v2s validation statements.

Freeze the plan before running. The replay reconstructs inputs, prompts and sources.
Only a new local checker run on the original external theorem awards proof credit.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent / "skill" / "scripts"
sys.path[:0] = [str(HERE), str(SCRIPTS)]

import loop_pilot as pilot
import minif2f_sample as source
from pilot_verify import require, verify_row
from mathproof_core import gate, statement

MODEL = "llama3.2:latest"
DIGEST = "a80c4f17acd55265feec403c7aef86be0c25983ab279d83f3bcd3abbcb5b8b72"
SEED = 58
MARGIN = 2
CAP = 12000
BRIDGE = "floor_statement_binding"


def write_new(path, value):
    with path.open("x", encoding="utf-8") as stream:
        stream.write(pilot.encode(value) + "\n")


def design(data, project):
    rows = source.sample(data)
    # Only the formal statement may cross into an agent context.
    cases = [dict(id=r["name"], claim=r["theorem"], proof_steps=[]) for r in rows]
    props = {r["name"]: r["prop"] for r in rows}
    config = dict(model=MODEL, digest=DIGEST, preamble=source.OPEN,
                  project=str(project), scripts=str(SCRIPTS))
    for case in cases:
        statement.build("pilot/" + case["id"], "pilot_target", props[case["id"]], source.OPEN)
    jobs = pilot.design(cases, [SEED])
    plan = pilot.manifest(SCRIPTS, project, config, pilot.encode(cases).encode(),
                          pilot.encode(props).encode(), [SEED], CAP)
    for script in (Path(__file__), HERE / "minif2f_sample.py", HERE / "pilot_verify.py"):
        plan["sha256"][script.name] = pilot.digest(script.read_bytes())
    plan.update(benchmark="miniF2F-v2s", revision=source.REVISION, split="valid",
                dataset_sha256=pilot.digest(data), strata=list(source.GROUPS),
                order=[[c["id"], s, arm] for c,s,arm in jobs],
                margin_net_targets=MARGIN, worker_seconds=pilot.WORKER_SECONDS,
                credit="complete trial, clean final, checked original statement and type bridge",
                tactics=list(pilot.TACTICS))
    return plan, config, jobs, {r["name"]: r for r in rows}


def pinned(args, pin):
    meta = design(args.data.read_bytes(), args.project)
    raw = args.plan.read_bytes()
    require(pilot.digest(raw) == pin, "wrong plan digest")
    require(raw == (pilot.encode(meta[0]) + "\n").encode(), "changed plan or runtime")
    return meta


def run(args):
    plan, config, jobs, items = pinned(args, args.pin)
    start = time.monotonic()
    out = args.run
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    rows = []
    for case, seed, arm in jobs:
        left = int(start + CAP - time.monotonic())
        require(left > 0, "incomplete campaign")
        key = f"{case['id']}-{seed}-{arm}"
        row = pilot.trajectory(out/key, case, items[case["id"]]["prop"], arm, seed, config,
                               min(pilot.WALL, left))
        rows.append(row)
        write_new(out/key/"row.json", row)
        print(f"{len(rows)}/{len(jobs)} {key} {row['seconds']}s ok={row['ok']}", flush=True)
        if not row["ok"] and any(k in str(row["error"]) for k in ("digest", "model changed", "HTTP request failed")):
            raise ValueError("incomplete campaign, local model unavailable or changed")
    elapsed = time.monotonic()-start
    require(elapsed <= CAP, "campaign deadline exceeded")
    require(pinned(args, args.pin)[0] == plan, "changed plan")
    write_new(out/"complete.json", dict(plan=args.pin, seconds=elapsed, rows=rows))
    print("Completion SHA-256", pilot.digest((out/"complete.json").read_bytes()))


def candidate(item, answer):
    """No generated text or serialized Lean file is used to construct this source."""
    pilot.validate(answer, pilot.schema(0, False))
    body = pilot.proof(answer)
    original = item["theorem"]
    require(source.proposition(item["name"], original) == item["prop"], "ledger type changed")
    alias = f"theorem {BRIDGE} : ({item['prop']}) := @{item['name']}\n"
    return (source.PREFIX + original + "\n" + body + "\n" + alias).encode()


def replay(args):
    plan, config, jobs, items = pinned(args, args.pin)
    raw = (args.run/"complete.json").read_bytes()
    require(pilot.digest(raw) == args.receipt, "changed completion")
    complete = json.loads(raw)
    rows = complete["rows"]
    require(complete["plan"] == args.pin and len(rows) == len(jobs), "incomplete grid")
    require(0 < complete["seconds"] <= CAP, "invalid campaign time")
    proofs, seen, attempts = {}, set(), []
    for row, (case, seed, arm) in zip(rows, jobs):
        key = f"{case['id']}-{seed}-{arm}"
        folder = args.run/key
        require((folder/"row.json").read_bytes() == (pilot.encode(row)+"\n").encode(), "row changed")
        item = items[case["id"]]
        checked = verify_row(folder, case, item["prop"], arm, seed, config, row, seen)
        require(0 <= row["seconds"] <= pilot.WALL, "invalid trial duration")
        require(row["replayed"] and 1 <= row["calls"] <= pilot.MAX_RUNS, "missing trial receipts")
        if row["ok"]:
            require(row["calls"] == pilot.MAX_RUNS, "missing generation")
        sha = None
        if checked is not None:
            content = candidate(item, row["answer"])
            sha = pilot.digest(content)
            proofs[sha] = (item["name"], content)
        attempts.append(dict(id=case["id"], arm=arm, candidate=sha, stratum=item["stratum"]))
    require(sum(r["seconds"] for r in rows) <= complete["seconds"] + .001*len(rows), "inconsistent time")
    require(pinned(args, args.pin)[0] == plan, "changed plan")
    return complete, proofs, attempts


def check(proofs, directory, project):
    directory.mkdir(mode=0o700, parents=True, exist_ok=False)
    results = {}
    for sha, (name, content) in proofs.items():
        (directory/f"{sha}.lean").write_bytes(content)
        start = time.monotonic()
        report = gate.run_checker(content, name, project)
        seconds = time.monotonic() - start
        write_new(directory/f"{sha}.json", report)
        statuses = [gate.outcome(report, d)[0] for d in (name, BRIDGE)]
        passed = statuses == ["pass", "pass"] and report.get("pinned") is True
        results[sha] = dict(name=name, passed=passed, seconds=seconds)
        print(name, sha[:12], "PASS" if passed else "FAIL", flush=True)
    return results


def score(attempts, checks):
    expected = {r["candidate"]: r["id"] for r in attempts if r["candidate"]}
    require(checks.keys() == expected.keys(), "missing or extra results")
    for sha, name in expected.items():
        require(checks[sha]["name"] == name and type(checks[sha]["passed"]) is bool, "wrong gate result")
    arms = {}
    for row in attempts:
        pair = arms.setdefault(row["id"], {})
        require(row["arm"] not in pair, "duplicate arm")
        pair[row["arm"]] = bool(row["candidate"] and checks[row["candidate"]]["passed"])
    require(arms and all(set(p) == {"baseline","loop"} for p in arms.values()), "unpaired sample")
    counts = {arm: sum(p[arm] for p in arms.values()) for arm in ("baseline","loop")}
    wins = sum(p["loop"] and not p["baseline"] for p in arms.values())
    losses = sum(p["baseline"] and not p["loop"] for p in arms.values())
    return dict(successes=counts, total=len(arms), wins=wins, losses=losses,
                ties=len(arms)-wins-losses, margin_met=wins-losses >= MARGIN, by_target=arms)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("freeze","run","replay","gate"))
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--pin")
    parser.add_argument("--run", type=Path)
    parser.add_argument("--receipt")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.project = args.project.resolve()
    if args.action == "freeze":
        plan = design(args.data.read_bytes(), args.project)[0]
        write_new(args.plan, plan)
        print("Plan SHA-256", pilot.digest(args.plan.read_bytes()))
        return
    if not (args.pin and args.run):
        parser.error("provide --pin and --run")
    if args.action == "run":
        run(args)
        return
    if not args.receipt:
        parser.error("provide --receipt")
    complete, proofs, attempts = replay(args)
    print(len(attempts), "replayed trials,", len(proofs), "distinct final candidates")
    if args.action == "gate":
        if not args.out:
            parser.error("provide --out for a new check directory")
        checks = check(proofs, args.out, args.project)
        pinned(args, args.pin)
        result = score(attempts, checks)
        write_new(args.out/"results.json", dict(plan=args.pin, receipt=args.receipt,
                  attempts=attempts, checks=checks, comparison=result))
        print(result["successes"])


if __name__ == "__main__":
    main()
