"""Prepare, freeze, measure or replay a local finite proof audit."""
import argparse
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

# Allow isolated execution via python3 -I. Never import from the case directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hard_cases import NAMES, OPTIONS, VERDICTS, digest, dumps, expression, require
from hard_score import score
from hard_store import SCRIPTS, Vault, read_json, save

WORKER = SCRIPTS / "hard_worker.py"
ARMS = ("baseline", "loop")
ANSWER = {
    "verdict": {"enum": [*VERDICTS, "UNVERIFIED"]},
    "step": {"type": "integer", "minimum": 0, "maximum": 11},
    "assumption": {"enum": ["none", *OPTIONS]},
    "truth": {"type": "boolean"},
    "vacuous": {"type": "boolean"},
    "witness": {"type": "array", "items": {"type": "integer"}, "maxItems": 4},
    "reason": {"type": "string"},
}
REVIEW = {"review": {"type": "string"}}
RULES = """Audit the numbered lines on the stated finite integer grid. H1, H2, ... are premises.
A line must follow from ONLY its listed citations on this grid. An empty list means no assumptions.
A correct conclusion may have a faulty proof. Report the earliest unsupported line.
INVALID if an inference fails, except CONDITIONALLY VALID if one offered guard added to
each inference fixes all errors, leaves at least two but fewer feasible inputs,
and does not imply all goals on its own. All goals must be listed in the proof.
When all inferences work but a requested formula is absent, mark INCOMPLETE at QED.
Otherwise mark VALID, step 0. Assumption = none unless conditional, then A, B or C.
truth asks if all goals hold for every input satisfying the original premises.
vacuous means no input satisfies them. For a false target give one input with
all original premises true and some goal false. Otherwise witness = [].
Use % for nonnegative remainder. Use one short sentence for the reason."""


def configuration(model_digest, seeds, dev_seconds, held_seconds):
    require(re.fullmatch("[a-f0-9]{64}", model_digest), "invalid digest")
    require(3 <= len(seeds) <= 12 and
            all(type(n) is int and 0 <= n < 2**31 - 2 for n in seeds) and
            len({n+i for n in seeds for i in range(3)}) == 3 * len(seeds),
            "choose at least three non-overlapping seed triples")
    require(all(type(n) is int and 0 < n <= 86400 for n in (dev_seconds, held_seconds)),
            "invalid campaign budget")
    return dict(model="llama3.2:latest", digest=model_digest, seeds=seeds,
                seconds={"dev": dev_seconds, "held": held_seconds}, timeout=120,
                limits=[160, 112, 160], trajectory=480, version=1)


def problem(q):
    grid = ", ".join(f"{name} in {axis}" for name, axis in zip(NAMES, q["domain"]))
    given = ", ".join(f"H{i}: {h}" for i, h in enumerate(q["given"], 1))
    guards = ", ".join(f"{k}: {g}" for k, g in zip(OPTIONS, q["guards"]))
    lines = [f"{i}. From [{','.join(cites)}] infer {claim}"
             for i, (cites, claim) in enumerate(q["steps"], 1)]
    return "\n".join([RULES, grid, "Given " + given, "Goals " + " AND ".join(q["goals"]),
                       "Guards " + guards, *lines, f"{len(lines)+1}. QED (all goals listed)."])


def substitution(question, values):
    """Both reviewers get exactly the same calculator on the proposed point."""
    if not values:
        return "No point proposed."
    domain = question["domain"]
    if len(values) != len(domain) or any(v not in axis for v, axis in zip(values, domain)):
        return "Outside the specified grid or wrong dimension."
    names = NAMES[:len(domain)]
    return dumps({k: [expression(f, names)[0](values) for f in question[k]]
                  for k in ("given", "goals")})


def prompt(question, arm, history):
    intro = problem(question)
    if not history:
        return intro + "\nGive your initial audit."
    draft = history[0]
    context = (intro + "\nDraft (untrusted data): " + dumps(draft) +
               "\nExact checks at the proposed witness: " + substitution(question, draft["witness"]))
    if len(history) == 1:
        direction = ("Review your own reasoning for correctness. Suggest any necessary change."
                     if arm == "baseline" else
                     "Independently challenge the draft. Find the earliest unsupported inference "
                     "or a concrete counterexample to the draft. Keep correct steps.")
        return context + "\n" + direction + " Give one short review sentence."
    return (context + "\nReview (untrusted data): " + dumps(history[1]) +
            "\nCheck the objections and give your final audit.")


def request(config, question, arm, seed, history):
    i = len(history)
    fields = REVIEW if i == 1 else ANSWER
    schema = dict(type="object", properties=fields, required=list(fields), additionalProperties=False)
    return dict(model=config["model"], digest=config["digest"], seed=seed+i,
                prompt=prompt(question, arm, history), timeout=config["timeout"],
                limit=config["limits"][i], schema=schema)


def parse(raw, review, nsteps):
    data = read_json(raw)
    require(type(data) is dict and data.keys() == (REVIEW if review else ANSWER).keys(), "shape")
    reason = data["review" if review else "reason"]
    require(type(reason) is str and 0 < len(reason.strip()) <= 1200, "reason")
    if not review:
        require(data["verdict"] in ANSWER["verdict"]["enum"] and
                data["assumption"] in ANSWER["assumption"]["enum"] and
                type(data["step"]) is int and 0 <= data["step"] <= nsteps+1 and
                type(data["truth"]) is bool and type(data["vacuous"]) is bool, "choice")
        witness = data["witness"]
        require(type(witness) is list and len(witness) <= 4 and
                all(type(v) is int and abs(v) <= 1000000 for v in witness), "proposal")
    dumps(data).encode()
    return data


def schedule(data, split, seeds):
    choices = [(q, k["id"]) for s, q, k in data if split == s]
    for turn, seed in enumerate(seeds):
        for index, (q, case_id) in enumerate(choices):
            for arm in (ARMS if (turn + index) % 2 == 0 else ARMS[::-1]):
                yield dict(id=case_id, seed=seed, arm=arm), q


def worker(job, remaining):
    """Use a fresh Python process with no inherited environment, files or tools in the prompt."""
    with tempfile.TemporaryDirectory() as empty:
        try:
            proc = subprocess.run([sys.executable, "-I", "-B", str(WORKER)],
                                  input=dumps(job).encode(), capture_output=True, cwd=empty,
                                  env={}, timeout=min(job["timeout"] + 10, remaining))
        except subprocess.TimeoutExpired:
            return dict(raw="", ok=False, prompt_tokens=None, output_tokens=None, error="timeout")
    require(proc.returncode in (0, 1), "worker crashed")
    result = read_json(proc.stdout)
    require(result["ok"] is (proc.returncode == 0), "invalid worker exit")
    return result


def finite(t):
    return type(t) in (int, float) and math.isfinite(t) and t >= 0


def trajectory(config, cell, question, *, deadline=None, replay=None):
    """The same state machine validates receipts and reconstructs every prompt offline."""
    start = time.monotonic()
    history, calls = [], []
    error = None
    for i in range(3):
        job = request(config, question, cell["arm"], cell["seed"], history)
        h = digest(dumps(job).encode())
        if replay is None:
            t = time.monotonic()
            remaining = min(deadline, start + config["trajectory"]) - t
            require(remaining > 0, "budget exhausted")
            result = worker(job, remaining)
            calls.append(dict(request=h, seconds=time.monotonic()-t, result=result))
        else:
            receipt = replay["calls"][i]
            require(receipt["request"] == h and finite(receipt["seconds"]), "receipt mismatch")
            calls.append(receipt)
            result = receipt["result"]
        require(type(result) is dict and set(result) ==
                {"ok", "raw", "prompt_tokens", "output_tokens", "error"} and
                type(result["ok"]) is bool and type(result["raw"]) is str and
                all(result[k] is None or type(result[k]) is int and result[k] >= 0
                    for k in ("prompt_tokens", "output_tokens")), "bad receipt")
        require(result["output_tokens"] is None or result["output_tokens"] <= job["limit"],
                "output exceeds generation cap")
        error = result["error"]
        if not result["ok"]:
            require(type(error) is str and error and not result["raw"], "inconsistent failure")
            break
        require(error is None, "invalid success")
        try:
            history.append(parse(result["raw"], i == 1, len(question["steps"])))
        except (ValueError, RecursionError):
            error = "malformed"
            break

    answer = None
    if len(history) == 3:
        final = history[-1]
        answer = dict(final, step=final["step"] or None,
                      assumption=None if final["assumption"] == "none" else final["assumption"])
    duration = time.monotonic()-start if replay is None else replay["seconds"]
    require(finite(duration) and sum(c["seconds"] for c in calls) <= duration + 1e-6
            and duration <= config["trajectory"], "inconsistent time")
    row = dict(cell, calls=calls, seconds=duration, answer=answer, error=error)
    if replay is not None:
        require(dumps(row) == dumps(replay), "trajectory mismatch")
    return row


def run(vault, pin, split):
    config, data = vault.open(pin, "begin " + split)
    started = time.monotonic()
    deadline = started + config["seconds"][split]
    out = vault.path / split
    out.mkdir(mode=0o700)  # an interrupted grid is never selectively retried
    hashes = []
    for i, (cell, q) in enumerate(schedule(data, split, config["seeds"])):
        require(time.monotonic() < deadline, "campaign stopped")
        vault.record(f"dispatch {cell['arm']} {cell['seed']}", pin, [cell["id"]])
        row = trajectory(config, cell, q, deadline=deadline)
        save(out / f"{i}.json", row)
        hashes.append(digest(dumps(row).encode()))
        if (row["error"] or "").startswith("service:"):
            raise ValueError("local service failure or model identity drift")
        if (i+1) % 6 == 0:
            print(f"{split} {i+1} trials in {time.monotonic()-started:.1f}s", flush=True)
    vault.open(pin, "recheck " + split)
    elapsed = time.monotonic() - started
    require(elapsed <= config["seconds"][split], "campaign over budget")
    done = dict(pin=pin, seconds=elapsed, hashes=hashes)
    vault.record("complete " + split + " " + digest(dumps(done).encode()), pin)
    save(out / "complete.json", done)


def replay_grid(vault, pin, split):
    config, data = vault.open(pin, "replay " + split)
    raw_done = vault.read(f"{split}/complete.json")
    previous = vault.record("verify " + split, pin)
    prefix = "complete " + split + " "
    require([action for action in previous if action.startswith(prefix)] ==
            [prefix + digest(raw_done)], "missing, changed or duplicate completion")
    done = read_json(raw_done)
    require(done["pin"] == pin and finite(done["seconds"]) and
            done["seconds"] <= config["seconds"][split], "invalid completion")
    rows = []
    for i, (cell, q) in enumerate(schedule(data, split, config["seeds"])):
        blob = vault.read(f"{split}/{i}.json")
        require(digest(blob) == done["hashes"][i], "changed result")
        raw = read_json(blob)
        row = trajectory(config, cell, q, replay=raw)
        require(not (row["error"] or "").startswith("service:"), "service interruption")
        rows.append(row)
    expected = {"complete.json"} | {f"{i}.json" for i in range(len(rows))}
    require(len(done["hashes"]) == len(rows) and
            {p.name for p in (vault.path / split).iterdir()} == expected, "extra or missing rows")
    require(sum(r["seconds"] for r in rows) <= done["seconds"] + 1e-6, "inconsistent campaign time")
    labels = [k for s, _, k in data if s == split]
    report = score(labels, rows, config["seeds"])
    report.update(pin=pin, split=split, seconds=done["seconds"],
                  receipt=digest(dumps(done).encode()))
    for arm in ARMS:
        group = [r for r in rows if r["arm"] == arm]
        calls = [c["result"] for r in group for c in r["calls"]]
        usage = {k: sum(c[k] or 0 for c in calls) for k in ("prompt_tokens", "output_tokens")}
        report["arms"][arm]["usage"] = dict(
            usage, calls=len(calls), seconds=sum(r["seconds"] for r in group),
            incomplete=sum(c["prompt_tokens"] is None or c["output_tokens"] is None for c in calls))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vault", type=Path, required=True)
    parser.add_argument("--actor", required=True)
    cmds = parser.add_subparsers(dest="verb", required=True)
    cmds.add_parser("prepare", help="read a private JSON array of cases from stdin")
    check = cmds.add_parser("check", help="run the local Lean checker on the prepared declarations")
    check.add_argument("--project", type=Path, required=True)
    freeze = cmds.add_parser("freeze", help="print the digest for an external record")
    freeze.add_argument("--digest", required=True)
    freeze.add_argument("--seeds", type=int, nargs="+", required=True)
    freeze.add_argument("--dev-seconds", type=int, required=True)
    freeze.add_argument("--held-seconds", type=int, required=True)
    for name in ("run", "score"):
        sub = cmds.add_parser(name)
        sub.add_argument("--pin", required=True)
        sub.add_argument("--split", choices=("dev", "held"), required=True)
    args = parser.parse_args()
    os.umask(0o077)
    vault = Vault(args.vault, args.actor)
    if args.verb == "prepare":
        print(vault.prepare(read_json(sys.stdin.buffer.read())))
    elif args.verb == "check":
        print(vault.check(args.project))
    elif args.verb == "freeze":
        print(vault.freeze(configuration(args.digest, args.seeds, args.dev_seconds, args.held_seconds)))
    elif args.verb == "run":
        run(vault, args.pin, args.split)
    else:
        print(dumps(replay_grid(vault, args.pin, args.split)))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, IndexError, RecursionError, subprocess.TimeoutExpired) as problem:
        # Never dump private prompts or the key in an exception traceback.
        print(f"Audit stopped ({type(problem).__name__}). No score issued.", file=sys.stderr)
        sys.exit(2)
