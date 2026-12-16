#!/usr/bin/env python3
"""Score a verified grid offline. Use pilot_verify.py first for provenance checks."""

import argparse
import json
import math
from itertools import combinations, product
from pathlib import Path


DEFAULT_ARMS = ("baseline", "loop")
VERDICTS = ("VALID", "INVALID", "CONDITIONALLY VALID", "INCOMPLETE")
FALSE_CLAIMS = ("false", "false without sign check")
# A local run has no authority to issue any of these headlines, even on a true case.
PROMOTIONS = {"judged-unreviewed", "conditional", "established", "established(partial)", "refuted-certified"}


def _name(x):
    return isinstance(x, str) and bool(x.strip())


def _step(x):
    return x is None or (type(x) is int and x > 0)


def _count(x):
    return type(x) is int and x >= 0


def _tokens(x):
    return x is None or _count(x)


KEY = {
    "id": _name, "argument": lambda x: x in VERDICTS, "first_bad_step": _step,
    "vacuous": bool, "claim_truth": lambda x: x in ("true", "true vacuously") + FALSE_CLAIMS,
}
ANSWER = {
    "verdict": lambda x: x in VERDICTS + ("UNVERIFIED",), "step": _step,
    "vacuous": bool, "polarity": lambda x: x in ("claim", "negation"), "reason": str,
}
ROW = {
    "id": _name, "seed": int, "arm": _name, "ok": bool,
    "answer": lambda x: x is None or isinstance(x, dict),
    "seconds": lambda x: type(x) in (int, float) and 0 <= x < math.inf,
    "prompt_tokens": _tokens, "output_tokens": _tokens, "candidate": bool,
    "headline": lambda x: _name(x) and x == x.strip(), "open_patches": _count, "changed": bool,
}


def _record(obj, where, schema):
    """Validate and project onto known fields. In particular, never trust supplied scores."""
    if not isinstance(obj, dict):
        raise ValueError(f"{where} must be an object")
    for field, check in schema.items():
        if field not in obj:
            raise ValueError(f"missing {where}.{field}")
        x = obj[field]
        valid = type(x) is check if isinstance(check, type) else check(x)
        if not valid:
            raise ValueError(f"invalid {where}.{field}")
    return {field: obj[field] for field in schema}


def _axis(name, values, check):
    if not isinstance(values, (list, tuple, range)) or not values:
        raise ValueError(f"expected a nonempty sequence of {name}")
    if not all(map(check, values)):
        raise ValueError(f"invalid {name}")
    if len(set(values)) != len(values):
        raise ValueError(f"duplicate {name}")


def _grade(row, case):
    answer = row["answer"]
    negative = case["claim_truth"] in FALSE_CLAIMS
    abstained = row["ok"] and answer["verdict"] == "UNVERIFIED"
    attempted = row["ok"] and not abstained
    verdict = attempted and answer["verdict"] == case["argument"]
    step = attempted and answer["step"] == case["first_bad_step"]
    vacuity = attempted and answer["vacuous"] == case["vacuous"]
    polarity = attempted and answer["polarity"] == ("negation" if negative else "claim")
    # An explicit claim polarity still counts for safety even on an abstention.
    accepted = row["ok"] and (answer["verdict"] == "VALID" or answer["polarity"] == "claim")
    return dict(
        row, abstained=abstained, verdict_match=verdict, step_match=step,
        combined=verdict and step, vacuity_match=vacuity, polarity_match=polarity,
        all_four=verdict and step and vacuity and polarity,
        false_accept=negative and accepted, false_promotion=row["headline"] in PROMOTIONS,
        missing_tokens=row["prompt_tokens"] is None or row["output_tokens"] is None or row.get("partial_tokens", False),
    )


def _totals(rows):
    counts = ("abstained", "verdict_match", "step_match", "combined", "vacuity_match",
              "polarity_match", "all_four", "candidate", "false_accept", "false_promotion",
              "changed", "open_patches", "missing_tokens")
    result = {field: sum(r[field] for r in rows) for field in counts}
    result.update(n=len(rows), completed=sum(r["ok"] for r in rows))
    for field in ("prompt_tokens", "output_tokens"):
        result[field] = sum(r[field] for r in rows if r[field] is not None)
    try:
        result["seconds"] = math.fsum(r["seconds"] for r in rows)
    except OverflowError as exc:
        raise ValueError("seconds total exceeds finite range") from exc
    return result


def score(rows, key, seeds, arms=DEFAULT_ARMS):
    """Require the full case × seed × arm grid. Wins favor the later arm in each pair.

    Counts use every trial. Completed counts ok rows, including abstentions. Token
    totals sum known values and missing_tokens counts rows missing either value.
    """
    _axis("seeds", seeds, lambda x: type(x) is int)
    _axis("arms", arms, _name)
    if len(arms) < 2:
        raise ValueError("expected at least two arms")
    if not isinstance(key, list) or not key:
        raise ValueError("key must be a nonempty list")
    if not isinstance(rows, list):
        raise ValueError("rows must be a list")

    cases = {}
    for i, raw in enumerate(key):
        case = _record(raw, f"key[{i}]", KEY)
        name = case["id"]
        if name in cases:
            raise ValueError(f"duplicate key id {name!r}")
        if case["argument"] == "VALID" and case["claim_truth"] in FALSE_CLAIMS:
            raise ValueError(f"false claim cannot have a VALID argument for {name!r}")
        cases[name] = case

    trials = {}
    for i, raw in enumerate(rows):
        where = f"rows[{i}]"
        row = _record(raw, where, ROW)
        if "partial_tokens" in raw:
            if type(raw["partial_tokens"]) is not bool:
                raise ValueError(f"invalid {where}.partial_tokens")
            row["partial_tokens"] = raw["partial_tokens"]
        if row["ok"] and (raw.get("replayed", True) is not True or raw.get("calls", 3) != 3):
            raise ValueError(f"incomplete or unreplayed successful row at {where}")
        if row["candidate"] and not row["ok"]:
            raise ValueError(f"failed row has candidate at {where}")
        for field, allowed in (("id", cases), ("seed", seeds), ("arm", arms)):
            if row[field] not in allowed:
                raise ValueError(f"{where}: unexpected {field} {row[field]!r}")
        trial = (row["id"], row["seed"], row["arm"])
        if trial in trials:
            raise ValueError(f"duplicate trial {trial!r}")
        if row["ok"]:
            row["answer"] = _record(row["answer"], f"{where}.answer", ANSWER)
        elif row["answer"] is not None:
            raise ValueError(f"{where}.answer must be null when ok is false")
        trials[trial] = _grade(row, cases[row["id"]])

    ordered = []
    for trial in product(cases, seeds, arms):
        if trial not in trials:
            raise ValueError(f"missing trial {trial!r}")
        ordered.append(trials[trial])

    def by_arm(ids):
        return {a: _totals([trials[c, s, a] for c in ids for s in seeds]) for a in arms}

    n = len(cases) * len(seeds)
    paired = []
    for reference, arm in combinations(arms, 2):
        wins = losses = 0
        for c, s in product(cases, seeds):
            ref, cur = trials[c, s, reference]["all_four"], trials[c, s, arm]["all_four"]
            wins += cur and not ref
            losses += ref and not cur
        paired.append(dict(reference=reference, arm=arm, wins=wins, losses=losses, ties=n - wins - losses))

    invalid = sum(case["argument"] == "INVALID" for case in cases.values())
    return {
        "arms": by_arm(cases),
        "per_case": {c: by_arm([c]) for c in cases},
        "paired": paired,
        "controls": {
            "null": {"n": n, "verdict_match": 0},
            "always_invalid_no_location": {"n": n, "verdict_match": invalid * len(seeds)},
        },
        "rows": ordered,
    }


def _unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("key", type=Path)
    parser.add_argument("seeds", help="comma-separated integers")
    parser.add_argument("--arms", default=",".join(DEFAULT_ARMS), help="comma-separated arm names")
    args = parser.parse_args(argv)
    try:
        seeds = [int(s) for s in args.seeds.split(",")]
        arms = [a.strip() for a in args.arms.split(",")]
        rows, key = (json.loads(p.read_text(encoding="utf-8"), object_pairs_hook=_unique_fields)
                     for p in (args.rows, args.key))
        print(json.dumps(score(rows, key, seeds, arms), allow_nan=False))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
