"""Paired, bounded formal proof attempts on pinned miniF2F-v2s validation statements.

Freeze the plan before running. The replay reconstructs inputs, prompts and sources.
Keep the latest candidate that passes the local checker for the original theorem.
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
RETENTION_GAIN = 1
CAP = 12000
BRIDGE = "floor_statement_binding"


def write_new(path, value):
    with path.open("x", encoding="utf-8") as stream:
        stream.write(pilot.encode(value) + "\n")


EXPERIMENTS = {
    "review": ("baseline", "loop"),
    "continuation": pilot.REVISION_ARMS,
    "goals": pilot.GOAL_ARMS,
    "fallback": ("fixed", "guided"),
    "menu": pilot.MENU_ARMS,
    "wording": pilot.WORDING_ARMS,
}


def opening_menus(rows, block):
    """A Williams design across two consecutive 12-target blocks.

    Relabel the first row to give the canonical order. Within each stratum
    every tactic occupies every position and precedes each other tactic once.
    """
    w = (0, 1, 7, 2, 6, 3, 5, 4)
    require(len(pilot.TACTICS) == len(w), "expected eight tactics")
    menus = {}
    for group_index, group in enumerate(source.GROUPS):
        names = [r["name"] for r in rows if r["stratum"] == group]
        names.sort(key=lambda n: pilot.digest(("BM-003/menu-row/v1/" + n).encode()))
        for rank, name in enumerate(names):
            shift = (4 * (block % 2) + 2 * group_index + rank) % 8
            menus[name] = [pilot.TACTICS[w.index((v + shift) % 8)] for v in w]
    return menus


def continuation_jobs(cases, rows, experiment="continuation"):
    """Balance the first arm two to two within each predeclared stratum."""
    first = set()
    policy = "continue" if experiment == "continuation" else experiment
    salt = f"BM-003/{policy}/v1/"
    for group in source.GROUPS:
        names = [row["name"] for row in rows if row["stratum"] == group]
        require(len(names) == 4, "expected four targets per stratum")
        first.update(sorted(names, key=lambda n: pilot.digest((salt + n).encode()))[:2])
    arms = EXPERIMENTS[experiment]
    return [(case, SEED, arm) for case in cases
            for arm in (arms[::-1] if case["id"] in first else arms)]


def design(data, project, block=0, experiment="review"):
    require(experiment in EXPERIMENTS, "unknown experiment")
    rows = source.sample(data, block)
    # Only the formal statement may cross into an agent context.
    cases = [dict(id=r["name"], claim=r["theorem"], proof_steps=[]) for r in rows]
    if experiment in ("menu", "wording"):
        menus = opening_menus(rows, block)
        for case in cases:
            case["opening_menu"] = menus[case["id"]]
    props = {r["name"]: r["prop"] for r in rows}
    config = dict(model=MODEL, digest=DIGEST, preamble=source.OPEN,
                  project=str(project), scripts=str(SCRIPTS))
    for case in cases:
        statement.build("pilot/" + case["id"], "pilot_target", props[case["id"]], source.OPEN)
    jobs = (continuation_jobs(cases, rows, experiment) if experiment != "review"
            else pilot.design(cases, [SEED]))
    plan = pilot.manifest(SCRIPTS, project, config, pilot.encode(cases).encode(),
                          pilot.encode(props).encode(), [SEED], CAP)
    for script in (Path(__file__), HERE / "minif2f_sample.py", HERE / "pilot_verify.py"):
        plan["sha256"][script.name] = pilot.digest(script.read_bytes())
    plan.update(experiment=experiment, benchmark="miniF2F-v2s", revision=source.REVISION, split="valid",
                dataset_sha256=pilot.digest(data), strata=list(source.GROUPS),
                order=[[c["id"], s, arm] for c,s,arm in jobs],
                margin_net_targets=MARGIN, worker_seconds=pilot.WORKER_SECONDS,
                sample_block=block, max_checks_per_trial=2, selection="latest-verified",
                credit="checked original declaration and binding, revision preferred over draft",
                tactics=list(pilot.TACTICS))
    if experiment != "review":
        plan.update(reviewer="loop", partial="Tactic.unsolvedGoals with visible goal only",
                    success="matched checked extension win and no losses")
        if experiment in ("menu", "wording"):
            if experiment == "wording":
                plan.update(instructions=dict(pilot.WORDING), selector="same Williams order, opening instruction only (v1)")
            else:
                plan["selector"] = "Williams order, opening prompt and schema only (v1)"
            plan.update(menus=menus,
                        continuation="repeat only: nlinarith, or grind after nlinarith (v1)",
                        success="net gain of at least two checked targets")
        if experiment == "fallback":
            plan["control"] = "repeat only: nlinarith, or grind after nlinarith (v1)"
        if experiment in ("goals", "fallback"):
            plan.update(selector="visible single numeric goal, then avoid immediate repeats (v1)",
                        success="checked win on matched changed choice and no losses")
    else:
        plan["minimum_loop_recoveries"] = RETENTION_GAIN
    return plan, config, jobs, {r["name"]: r for r in rows}


def pinned(args, pin):
    meta = design(args.data.read_bytes(), args.project, getattr(args, "block", 0),
                  getattr(args, "experiment", "review"))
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
        require(left >= pilot.WALL, "insufficient campaign time for a full trial")
        key = f"{case['id']}-{seed}-{arm}"
        row = pilot.trajectory(out/key, case, items[case["id"]]["prop"], arm, seed, config, pilot.WALL)
        rows.append(row)
        write_new(out/key/"row.json", row)
        print(f"{len(rows)}/{len(jobs)} {key} {row['seconds']}s ok={row['ok']}", flush=True)
        if not row["ok"] and row["error"] == "worker cannot find the frozen statement":
            raise ValueError("incomplete campaign, worker ledger unavailable")
        if not row["ok"] and any(k in str(row["error"]) for k in ("digest", "model changed", "HTTP request failed")):
            raise ValueError("incomplete campaign, local model unavailable or changed")
    elapsed = time.monotonic()-start
    require(elapsed <= CAP, "campaign deadline exceeded")
    require(pinned(args, args.pin)[0] == plan, "changed plan")
    write_new(out/"complete.json", dict(plan=args.pin, seconds=elapsed, rows=rows))
    print("Completion SHA-256", pilot.digest((out/"complete.json").read_bytes()))


def candidate(item, answer, prefix=None):
    """No generated text or serialized Lean file is used to construct this source."""
    pilot.validate(answer, pilot.schema(0, False))
    body = pilot.proof(answer, prefix)
    original = item["theorem"]
    require(source.proposition(item["name"], original) == item["prop"], "ledger type changed")
    alias = f"theorem {BRIDGE} : ({item['prop']}) := @{item['name']}\n"
    return (source.PREFIX + original + "\n" + body + "\n" + alias).encode()


def nominate(proofs, item, answer, prefix=None):
    if answer is None:
        return None
    content = candidate(item, answer, prefix)
    sha = pilot.digest(content)
    proofs[sha] = (item["name"], content)
    return sha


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
        require(0 <= row["seconds"], "invalid trial duration")
        require(row["replayed"] and 1 <= row["calls"] <= pilot.MAX_RUNS, "missing trial receipts")
        if row["ok"]:
            require(row["calls"] == pilot.MAX_RUNS, "missing generation")
        draft = nominate(proofs, item, row.get("draft"))
        final = nominate(proofs, item, row["answer"], row.get("prefix")) if checked is not None else None
        attempt = dict(id=case["id"], arm=arm, draft=draft, candidate=final, stratum=item["stratum"])
        if arm in pilot.PARTIAL_ARMS:
            attempt.update(partial=row["partial"], prefix=row["prefix"])
        if arm in pilot.CHOICE_ARMS:
            attempt.update(choice=row["choice"], pair_key=row["pair_key"])
        if "opening_menu" in case:
            attempt.update(menu=row["menu"], opening=row["opening"])
        attempts.append(attempt)
    require(sum(r["seconds"] for r in rows) <= complete["seconds"] + .001*len(rows), "inconsistent time")
    require(pinned(args, args.pin)[0] == plan, "changed plan")
    return complete, proofs, attempts


def check(proofs, directory, project):
    directory.mkdir(mode=0o700, parents=True, exist_ok=False)
    results = {}
    for sha, (name, content) in proofs.items():
        require(pilot.digest(content) == sha, "wrong proof digest")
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


def verified(row, sha, checks):
    if sha is None:
        return False
    result = checks.get(sha)
    require(isinstance(result, dict) and result.get("name") == row["id"]
            and type(result.get("passed")) is bool, "wrong gate result")
    return result["passed"]


def paired(arms, labels=("baseline", "loop")):
    control, treatment = labels
    require(arms and all(set(p) == set(labels) for p in arms.values()), "unpaired sample")
    counts = {arm: sum(p[arm] for p in arms.values()) for arm in labels}
    wins = sum(p[treatment] and not p[control] for p in arms.values())
    losses = sum(p[control] and not p[treatment] for p in arms.values())
    return dict(successes=counts, total=len(arms), wins=wins, losses=losses,
                ties=len(arms)-wins-losses, margin_met=wins-losses >= MARGIN, by_target=arms)


def score(attempts, checks):
    """Compare arms under the historical, revision-only policy."""
    return preservation([{"draft": None, **row} for row in attempts], checks)["final_only"]


def guided_comparison(attempts, kept, finals, control):
    """Attribute a win only to a changed action on otherwise matched requests."""
    pairs = {}
    for row in attempts:
        prefix, partial = row["prefix"], row["partial"]
        choice, key = row["choice"], row["pair_key"]
        require(partial is None or partial in pilot.TACTICS and row["draft"] is None, "invalid partial tactic")
        if prefix is None:
            require(choice is None and key is None and (partial is None or row["candidate"] is None),
                    "unexpected selection without a prefix")
            continue
        require(prefix == partial and isinstance(key, str) and len(key) == 64
                and all(ch in "0123456789abcdef" for ch in key), "invalid matched request key")
        require(isinstance(choice, dict) and set(choice) == {"route", "proposed", "rule"}
                and choice["route"] in pilot.TACTICS and choice["proposed"] in pilot.TACTICS,
                "invalid decision")
        if row["arm"] == "guided":
            rule = choice["rule"]
            require((rule == "model" and choice["route"] == choice["proposed"])
                    or (rule == "numeric" and choice["route"] == "norm_num")
                    or (rule == "repeat" and choice["proposed"] == prefix), "invalid selection rule")
            require(choice["route"] != prefix, "repeated tactic")
        else:
            # The control can be reconstructed without reading the goal.
            require(choice == pilot.decision(control, prefix, choice["proposed"], ""),
                    "invalid selection rule")
        pairs.setdefault(row["id"], {})[row["arm"]] = row

    matched, changed, wins = [], [], []
    for name, pair in pairs.items():
        if len(pair) != 2:
            continue
        base, guided = pair[control], pair["guided"]
        if (base["prefix"] != guided["prefix"] or base["pair_key"] != guided["pair_key"]
                or base["choice"]["proposed"] != guided["choice"]["proposed"]):
            continue
        matched.append(name)
        if base["choice"]["route"] != guided["choice"]["route"]:
            changed.append(name)
            if finals[name]["guided"] and not kept[name][control]:
                wins.append(name)
    return dict(matched=matched, changed_choices=changed, guided_wins=wins)


def menu_comparison(attempts, experiment="menu"):
    """Count first-call choices independently of whether a revision succeeded."""
    arms = EXPERIMENTS[experiment]
    positions = {arm: [0] * len(pilot.TACTICS) for arm in arms}
    pairs = {}
    for row in attempts:
        arm, menu, opening = row["arm"], row["menu"], row["opening"]
        require(isinstance(menu, list)
                and tuple(menu) == pilot.tactic_menu({"opening_menu": menu}, arm, 0), "wrong menu")
        require(opening in menu or (opening is None and not row["draft"] and not row["candidate"]),
                "unknown opening")
        require(row["partial"] is None or row["partial"] == opening and row["draft"] is None,
                "wrong partial tactic")
        prefix, choice = row["prefix"], row["choice"]
        if prefix is not None:
            require(prefix == row["partial"] and isinstance(choice, dict)
                    and choice == pilot.decision(arm, prefix, choice.get("proposed"), ""),
                    "wrong fixed fallback")
        else:
            require(choice is None and row["pair_key"] is None, "unexpected continuation")
        if opening is not None:
            positions[arm][menu.index(opening)] += 1
        pairs.setdefault(row["id"], {})[arm] = row

    reordered, changed, missing = [], [], []
    to_first, from_first = [], []
    for name, pair in pairs.items():
        left, right = (pair[arm] for arm in arms)
        different = left["menu"] != right["menu"]
        if experiment == "wording":
            require(not different, "wording arms must share the opening menu")
        if different:
            reordered.append(name)
        if left["opening"] is None or right["opening"] is None:
            missing.append(name)
        elif (different or experiment == "wording") and left["opening"] != right["opening"]:
            changed.append(name)
            if experiment == "wording":
                if left["opening"] == left["menu"][0]:
                    from_first.append(name)
                elif right["opening"] == right["menu"][0]:
                    to_first.append(name)
    counts = dict(positions=positions, changed_openings=changed, missing_openings=missing)
    if experiment == "wording":
        return dict(counts, to_first=to_first, from_first=from_first)
    return dict(counts, reordered=reordered)


def preservation(attempts, checks, experiment="review"):
    """Choose within a single trajectory. Even a superseded draft must have a valid receipt."""
    require(experiment in EXPERIMENTS, "unknown experiment")
    labels = EXPERIMENTS[experiment]
    expected = {r[k] for r in attempts for k in ("draft", "candidate") if r[k] is not None}
    require(checks.keys() == expected, "missing or extra results")
    kept, finals, selections = {}, {}, []
    for row in attempts:
        name, arm = row["id"], row["arm"]
        pair = kept.setdefault(name, {})
        require(arm not in pair, "duplicate arm")
        draft = verified(row, row["draft"], checks)
        final = verified(row, row["candidate"], checks)
        finals.setdefault(name, {})[arm] = final
        stage = source_hash = None
        if final:
            stage, source_hash = "revision", row["candidate"]
        elif draft:
            stage, source_hash = "draft", row["draft"]
        pair[arm] = source_hash is not None
        selections.append(dict(id=name, arm=arm, stage=stage, source=source_hash))
    comparison, control = paired(kept, labels), paired(finals, labels)
    gained = {arm: n - control["successes"][arm] for arm, n in comparison["successes"].items()}
    result = dict(selections=selections, comparison=comparison, final_only=control, recovered=gained)
    if experiment == "review":
        result["retention_met"] = gained["loop"] >= RETENTION_GAIN
    elif experiment in ("menu", "wording"):
        result.update(menu_comparison(attempts, experiment))
    elif experiment in ("goals", "fallback"):
        result.update(guided_comparison(attempts, kept, finals, labels[0]))
        result["guidance_met"] = bool(result["guided_wins"]) and not comparison["losses"]
    else:
        # A win after an ordinary restart, or on a different draft, cannot
        # establish that continuing from the same partial tactic helped.
        restarts = {r["id"]: r["partial"] for r in attempts if r["arm"] == "restart"}
        wins = []
        for row in attempts:
            name, partial, prefix = row["id"], row["partial"], row["prefix"]
            require(partial is None or partial in pilot.TACTICS and row["draft"] is None,
                    "invalid partial tactic")
            if prefix is None:
                continue
            require(row["arm"] == "continue" and prefix == partial, "invalid prefix")
            if prefix == restarts[name] and finals[name]["continue"] and not kept[name]["restart"]:
                wins.append(name)
        result.update(extension_wins=wins, continuation_met=bool(wins) and not comparison["losses"])
    return result


def save_selected(directory, selections, proofs):
    """Export only verified bytes. Numeric filenames never use a problem name as a path."""
    selected = directory / "selected"
    selected.mkdir()
    for i, row in enumerate(selections, 1):
        sha = row["source"]
        if sha is None:
            continue
        name, content = proofs[sha]
        require(row["id"] == name and pilot.digest(content) == sha, "selected proof mismatch")
        path = selected / f"{i:03d}.lean"
        with path.open("xb") as stream:
            stream.write(content)
        row["file"] = path.relative_to(directory).as_posix()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("freeze","run","replay","gate"))
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--block", type=int, default=0, help="zero-based block of four per stratum")
    parser.add_argument("--experiment", choices=tuple(EXPERIMENTS), default="review")
    parser.add_argument("--pin")
    parser.add_argument("--run", type=Path)
    parser.add_argument("--receipt")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.project = args.project.resolve()
    if args.action == "freeze":
        plan = design(args.data.read_bytes(), args.project, args.block, args.experiment)[0]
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
    _, proofs, attempts = replay(args)
    print(len(attempts), "replayed trials,", len(proofs), "distinct candidates")
    if args.action == "gate":
        if not args.out:
            parser.error("provide --out for a new check directory")
        checks = check(proofs, args.out, args.project)
        pinned(args, args.pin)
        result = preservation(attempts, checks, args.experiment)
        save_selected(args.out, result["selections"], proofs)
        write_new(args.out/"results.json", dict(plan=args.pin, receipt=args.receipt,
                  attempts=attempts, checks=checks, **result))
        print("Retained", result["comparison"]["successes"], "final only", result["final_only"]["successes"])


if __name__ == "__main__":
    main()
