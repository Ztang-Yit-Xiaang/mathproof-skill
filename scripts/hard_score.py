"""Aggregate a complete two-arm grid of finite-domain proof evaluations.

Only verified cases contribute to scores. Rates are {count, total, rate}, with
None for an empty denominator. Unless explicitly grouped by case or family,
one observation is one case at one seed for one arm. No I/O or case-level
output. The caller validates labels and answer shapes and supplies failed
answers as None.
"""

from collections import Counter
from math import comb, exp, expm1, log, log1p


_ARMS = ("baseline", "loop")
_VERDICTS = ("VALID", "INVALID", "INCOMPLETE", "CONDITIONALLY VALID")
_BANDS = ("medium", "hard")


def _check_fields(record):
    # In Python True == 1 and False == 0, including inside tuple keys.
    if record["step"] is not None and type(record["step"]) is not int:
        raise ValueError("expected an integer step or null")
    if record["assumption"] is not None and type(record["assumption"]) is not str:
        raise ValueError("expected a string assumption ID or null")
    if type(record["truth"]) is not bool or type(record["vacuous"]) is not bool:
        raise ValueError("expected boolean truth and vacuity flags")


def _index_grid(cases, rows, seeds):
    if any(type(seed) is not int for seed in seeds):
        raise ValueError("expected integer seeds")
    seed_set = set(seeds)
    if len(seed_set) < 3 or len(seed_set) != len(seeds):
        raise ValueError("expected at least three distinct seeds without duplicates")

    ids, families = set(), set()
    for case in cases:
        key, family = case["id"], case["family"]
        if type(key) is not str or type(family) is not str:
            raise ValueError("expected string case and family identifiers")
        if key in ids or family in families:
            raise ValueError("duplicate case or family")
        ids.add(key)
        families.add(family)
        if type(case["verified"]) is not bool or type(case["arity"]) is not int:
            raise ValueError("invalid verification flag or arity")
        _check_fields(case)

    grid = {}
    for row in rows:
        key, arm, seed = row["id"], row["arm"], row["seed"]
        if (
            type(key) is not str or key not in ids or arm not in _ARMS
            or type(seed) is not int or seed not in seed_set
        ):
            raise ValueError("unknown grid cell")
        cell = key, arm, seed
        if cell in grid:
            raise ValueError("duplicate grid cell")
        answer = row["answer"]
        if answer is not None:
            _check_fields(answer)
        grid[cell] = answer

    # Membership and uniqueness above make cardinality sufficient. Check even
    # the excluded cases so a missing run cannot silently change the sample.
    if len(grid) != len(ids) * len(_ARMS) * len(seeds):
        raise ValueError("missing grid cells")
    return grid


def _domain(case):
    domain = {}
    for point in case["points"]:
        if (
            any(type(v) is not int for v in point["values"])
            or type(point["premise"]) is not bool
            or type(point["conclusion"]) is not bool
        ):
            raise ValueError("invalid domain point")
        domain[tuple(point["values"])] = point
    return domain


def _rate(count, total):
    return {"count": count, "total": total, "rate": count / total if total else None}


def _upper_95(events, total):
    """One-sided Clopper-Pearson endpoint solving P_p(X <= events) = .05."""
    if not total:
        return None
    if events == total:
        return 1.0
    if not events:
        return -expm1(log(0.05) / total)

    # At p >= events/total the largest term in this tail is the last.
    # Start there in log space and recur down to avoid overflowing binomials.
    low, high = events / total, 1.0
    log_coeff = log(comb(total, events))
    for _ in range(60):
        p = (low + high) / 2
        if p == low or p == high:
            break
        term = exp(log_coeff + events * log(p) + (total - events) * log1p(-p))
        cdf = term
        for i in range(events, 0, -1):
            term *= i / (total - i + 1) * ((1 - p) / p)
            if cdf + term == cdf:
                break
            cdf += term
        if cdf > 0.05:
            low = p
        else:
            high = p
    return high


def _sign_test(wins, losses):
    """Exact two-sided binomial sign test, with p=1 when every pair ties."""
    n = wins + losses
    tail = sum(comb(n, i) for i in range(min(wins, losses) + 1))
    return min(1.0, (2 * tail) / (1 << n))


def _paired(deltas, repeats=1):
    """Each delta is loop successes minus baseline successes for one case."""
    n = len(deltas)
    return {
        "total": n,
        "wins": sum(d > 0 for d in deltas),
        "losses": sum(d < 0 for d in deltas),
        "ties": deltas.count(0),
        "mean_delta": sum(deltas) / (n * repeats) if n else None,
    }


def _witness_result(values, arity, domain):
    if len(values) != arity:
        return "wrong_arity"
    if any(type(v) is not int for v in values):
        return "non_integer"
    point = domain.get(tuple(values))
    if point is None:
        return "off_domain"
    if not point["premise"]:
        return "premise_false"
    if point["conclusion"]:
        return "conclusion_true"
    return "valid"


def _accuracy(counts):
    n = counts["total"]
    return {
        "total": n,
        "verdict": _rate(counts["verdict"], n),
        "step": _rate(counts["step"], n),
        "joint": _rate(counts["joint"], n),
    }


class _Arm:
    def __init__(self):
        self.counts = Counter()
        self.by_verdict = {v: Counter() for v in _VERDICTS}
        self.by_band = {b: Counter() for b in _BANDS}
        self.accepted_families = set()
        self.covered_cases = set()
        self.witness = Counter()

    def add(self, case, answer, domain):
        """Record one verified trial and return its primary success flag."""
        target = case["verdict"]
        prediction = answer["verdict"] if answer is not None else None
        decided = prediction in _VERDICTS
        verdict = decided and prediction == target
        step = decided and answer["step"] == case["step"]
        joint = verdict and step
        c = self.counts
        for group in (c, self.by_verdict[target], self.by_band[case["band"]]):
            group["total"] += 1
            group["verdict"] += verdict
            group["step"] += step
            group["joint"] += joint

        c["failures"] += answer is None
        c["abstentions"] += prediction == "UNVERIFIED"
        c["truth"] += decided and answer["truth"] == case["truth"]
        c["vacuity"] += decided and answer["vacuous"] == case["vacuous"]
        if case["step"] is not None:
            c["localized_targets"] += 1
            c["first_error"] += step
            c["correct_verdict_on_localized"] += verdict
            c["localized_joint"] += joint

        if target == "VALID":
            c["rejected"] += decided and prediction != "VALID"
            c["unnecessary"] += answer is not None and answer["assumption"] is not None
        elif prediction == "VALID":
            # A contradictory step, truth flag or witness never excuses acceptance.
            c["accepted"] += 1
            self.accepted_families.add(case["family"])
        if target == "CONDITIONALLY VALID":
            c["matched"] += (
                decided and case["assumption"] is not None
                and answer["assumption"] == case["assumption"]
            )
        if not case["truth"]:
            c["false_targets"] += 1
            c["endorsed"] += decided and answer["truth"]
            c["valid_on_false"] += prediction == "VALID"

        if answer is not None and answer["witness"]:
            w = self.witness
            w["proposed"] += 1
            w["proposed_with_true_answer"] += answer["truth"]
            w["proposed_on_true_target"] += case["truth"]
            # Keep abstaining proposals in the denominator without giving credit.
            result = (
                _witness_result(answer["witness"], case["arity"], domain)
                if decided else "abstaining"
            )
            w[result] += 1
            if result == "valid":
                w["valid_with_true_answer"] += answer["truth"]
                if not case["truth"]:
                    w["covered"] += 1
                    self.covered_cases.add(case["id"])
        return joint

    def report(self, repeats):
        c, w = self.counts, self.witness
        n = c["total"]
        valid = self.by_verdict["VALID"]["total"]
        conditional = self.by_verdict["CONDITIONALLY VALID"]["total"]
        defective = n - valid
        families = defective // repeats  # Family is unique per case.
        accepted = len(self.accepted_families)
        return {
            **_accuracy(c),
            "first_error": _rate(c["first_error"], c["localized_targets"]),
            "conditional_localization": _rate(
                c["localized_joint"], c["correct_verdict_on_localized"]
            ),
            "step_given_verdict": _rate(c["joint"], c["verdict"]),
            "by_verdict": {v: _accuracy(group) for v, group in self.by_verdict.items()},
            "by_band": {b: _accuracy(group) for b, group in self.by_band.items()},
            "truth": _rate(c["truth"], n),
            "vacuity": _rate(c["vacuity"], n),
            "abstentions": _rate(c["abstentions"], n),
            "failures": _rate(c["failures"], n),
            "true_proof_rejection": _rate(c["rejected"], valid),
            "false_acceptance": _rate(c["accepted"], defective),
            "false_acceptance_by_family": {
                **_rate(accepted, families),
                "upper_95": _upper_95(accepted, families),
            },
            "false_conclusion_endorsement": _rate(c["endorsed"], c["false_targets"]),
            "valid_on_false_conclusion": _rate(c["valid_on_false"], c["false_targets"]),
            "assumption_match": _rate(c["matched"], conditional),
            "unnecessary_assumption": _rate(c["unnecessary"], valid),
            "witness": {
                "proposed": w["proposed"],
                "valid": w["valid"],
                "precision": _rate(w["valid"], w["proposed"]),
                "coverage": _rate(w["covered"], c["false_targets"]),
                "case_coverage": _rate(len(self.covered_cases), c["false_targets"] // repeats),
                "proposed_with_true_answer": w["proposed_with_true_answer"],
                "valid_with_true_answer": w["valid_with_true_answer"],
                "proposed_on_true_target": w["proposed_on_true_target"],
                "reasons": {reason: w[reason] for reason in (
                    "abstaining", "wrong_arity", "non_integer", "off_domain",
                    "premise_false", "conclusion_true",
                )},
            },
        }


def score(cases, rows, seeds):
    """Return JSON-ready counts, arm metrics, paired joint results and controls.

    Joint success requires the exact verdict and step (including None). Step
    uses all trials, first_error only labeled steps, conditional_localization
    only labeled steps with correct verdict. Only substantive verdicts earn
    credit. Rejection means a substantive non-VALID verdict on a VALID proof.
    False-conclusion endorsement uses the answer's truth flag. VALID verdicts
    on false targets are also counted separately. Assumption matching tests
    the ID independently of verdict correctness.

    Paired wins favor loop. By-case signs compare totals over seeds, while
    both mean deltas are differences in joint success rates. Controls are
    verdict-only predictions on the same verified trials as a single arm.
    """
    seeds = tuple(seeds)
    grid = _index_grid(cases, rows, seeds)
    repeats = len(seeds)
    arms = {arm: _Arm() for arm in _ARMS}
    by_seed = {seed: [] for seed in sorted(seeds)}
    case_deltas = []
    invalid = 0
    for case in cases:
        if not case["verified"]:
            continue
        domain = _domain(case)
        invalid += case["verdict"] == "INVALID"
        total_delta = 0
        for seed, deltas in by_seed.items():
            baseline = arms["baseline"].add(case, grid[case["id"], "baseline", seed], domain)
            loop = arms["loop"].add(case, grid[case["id"], "loop", seed], domain)
            delta = loop - baseline
            deltas.append(delta)
            total_delta += delta
        case_deltas.append(total_delta)

    verified = len(case_deltas)
    trials = verified * repeats
    by_case = _paired(case_deltas, repeats)
    wins, losses = by_case["wins"], by_case["losses"]
    by_case["non_ties"] = wins + losses
    by_case["sign_test_p"] = _sign_test(wins, losses)
    return {
        "counts": {
            "cases": len(cases),
            "verified_cases": verified,
            "excluded_unverified_cases": len(cases) - verified,
            "seeds": repeats,
            "rows": len(grid),
            "verified_rows": trials * len(arms),
            "excluded_unverified_rows": len(grid) - trials * len(arms),
        },
        "arms": {arm: stats.report(repeats) for arm, stats in arms.items()},
        "paired": {
            "by_seed": [{"seed": seed, **_paired(ds)} for seed, ds in by_seed.items()],
            "by_case": by_case,
        },
        "controls": {
            "null": _rate(0, trials),
            "always_invalid": _rate(invalid * repeats, trials),
        },
    }
