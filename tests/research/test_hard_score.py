"""Independent synthetic grids for scripts/hard_score.py."""

import importlib.util
import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from pathlib import Path


_PATH = Path(__file__).resolve().parents[2] / "scripts" / "hard_score.py"
_SPEC = importlib.util.spec_from_file_location("hard_score", _PATH)
_MODULE = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_MODULE)
score = _MODULE.score

SEEDS = (0, 1, 7)


def _point(values, premise, conclusion):
    return {"values": values, "premise": premise, "conclusion": conclusion}


def _case(name, verdict="INVALID", *, band="hard", verified=True, vacuous=False):
    truth = verdict == "VALID" or vacuous
    return {
        "id": f"synthetic-id-{name}",
        "family": f"synthetic-family-{name}",
        "band": band,
        "verified": verified,
        "verdict": verdict,
        "step": None if verdict == "VALID" else 1,
        "truth": truth,
        "vacuous": vacuous,
        "assumption": "synthetic-A" if verdict == "CONDITIONALLY VALID" else None,
        "arity": 1,
        "points": [_point([0], False, False), _point([1], not vacuous, truth)],
        "extra": "synthetic-extra",
    }


def _answer(case, **changes):
    fields = ("verdict", "step", "truth", "vacuous", "assumption")
    return {**{k: case[k] for k in fields}, "witness": [], **changes}


def _rows(case, *, baseline=None, loop=None, seeds=SEEDS):
    rows = []
    for arm, answers in (("baseline", baseline), ("loop", loop)):
        if answers is None:
            answers = [_answer(case) for _ in seeds]
        for seed, answer in zip(seeds, answers, strict=True):
            rows.append({
                "id": case["id"], "arm": arm, "seed": seed, "answer": answer,
                "extra": "synthetic-row",
            })
    return rows


class GridTests(unittest.TestCase):
    def test_grid_includes_even_excluded_cases(self):
        a, b = _case("a"), _case("b", verified=False)
        rows = _rows(a) + _rows(b)
        for broken in (
            rows[:-1],
            rows + [rows[-1]],
            rows[:-1] + [rows[0]],
            rows[:-1] + [dict(rows[-1], id="synthetic-unknown")],
            rows[:-1] + [dict(rows[-1], arm="other")],
            rows[:-1] + [dict(rows[-1], seed=42)],
        ):
            with self.assertRaises(ValueError) as error:
                score([a, b], broken, SEEDS)
            self.assertNotIn("synthetic", str(error.exception))

    def test_duplicate_ids_and_families(self):
        a, b = _case("a"), _case("b", verified=False)
        for field in ("id", "family"):
            duplicate = dict(b, **{field: a[field]})
            with self.assertRaisesRegex(ValueError, "duplicate"):
                score([a, duplicate], _rows(a) + _rows(duplicate), SEEDS)

    def test_integer_seeds_without_collisions(self):
        case = _case("a")
        for seeds in ((), (1, 2), (1, 2, 3, 1), (1, 2, False), (1, 2, 3.0), (1, 2, "3")):
            with self.assertRaises(ValueError):
                score([case], _rows(case, seeds=seeds), seeds)
        for seed in (False, 0.0):
            rows = _rows(case)
            rows[0]["seed"] = seed
            with self.assertRaises(ValueError):
                score([case], rows, SEEDS)

    def test_boolean_integer_aliases_cannot_earn_credit(self):
        for key, value in (("step", True), ("truth", 0), ("vacuous", 0)):
            case = _case("a")
            rows = _rows(case)
            rows[0]["answer"][key] = value
            with self.assertRaises(ValueError):
                score([case], rows, SEEDS)
        for key, value in (("verified", 1), ("step", True), ("arity", True)):
            case = dict(_case("a"), **{key: value})
            with self.assertRaises(ValueError):
                score([case], _rows(case), SEEDS)
        for key, value in (("values", [True]), ("premise", 1), ("conclusion", 0)):
            case = _case("a")
            case["points"][1][key] = value
            with self.assertRaises(ValueError):
                score([case], _rows(case), SEEDS)

    def test_assumption_ids_cannot_match_by_boolean_integer_alias(self):
        case = _case("c", "CONDITIONALLY VALID")
        rows = _rows(case)
        rows[0]["answer"]["assumption"] = True
        with self.assertRaises(ValueError):
            score([case], rows, SEEDS)
        case["assumption"] = 1
        with self.assertRaises(ValueError):
            score([case], _rows(case), SEEDS)

    def test_aggregate_is_silent_pure_and_json_round_trips(self):
        cases = [_case("x", "CONDITIONALLY VALID"), _case("y", verified=False)]
        rows = _rows(cases[0]) + _rows(cases[1])
        original = deepcopy((cases, rows))
        output = io.StringIO()
        with redirect_stdout(output), redirect_stderr(output):
            report = score(cases, rows, SEEDS)
        self.assertEqual(output.getvalue(), "")
        self.assertEqual((cases, rows), original)
        encoded = json.dumps(report, allow_nan=False)
        self.assertNotIn("synthetic", encoded)
        self.assertEqual(json.loads(encoded), report)
        self.assertEqual(report, score(cases[::-1], rows[::-1], SEEDS[::-1]))
        self.assertEqual(report["counts"], {
            "cases": 2, "verified_cases": 1, "excluded_unverified_cases": 1,
            "seeds": 3, "rows": 12, "verified_rows": 6, "excluded_unverified_rows": 6,
        })
        self.assertEqual(report["arms"]["loop"]["joint"]["count"], 3)
        self.assertEqual(report["controls"]["always_invalid"]["count"], 0)
        self.assertEqual(report["paired"]["by_case"]["total"], 1)

    def test_no_verified_cases(self):
        case = _case("a", verified=False)
        for cases, rows in (([], []), ([case], _rows(case))):
            report = score(cases, rows, SEEDS)
            arm = report["arms"]["baseline"]
            self.assertIsNone(arm["joint"]["rate"])
            self.assertIsNone(arm["false_acceptance_by_family"]["upper_95"])
            self.assertIsNone(arm["witness"]["precision"]["rate"])
            self.assertIsNone(report["paired"]["by_case"]["mean_delta"])
            self.assertIsNone(report["controls"]["null"]["rate"])
            json.dumps(report, allow_nan=False)


class MetricTests(unittest.TestCase):
    def assertRate(self, metric, count, total):
        self.assertEqual(metric["count"], count)
        self.assertEqual(metric["total"], total)
        self.assertEqual(metric["rate"], count / total if total else None)

    def test_accuracy_errors_breakdowns_and_controls(self):
        v = _case("v", "VALID", band="medium")
        i = _case("i")
        c = _case("c", "CONDITIONALLY VALID")
        t = _case("t", "INCOMPLETE", band="medium", vacuous=True)
        rows = _rows(v, loop=[
            _answer(v, verdict="INVALID", assumption="extra"),
            _answer(v, step=5),
            _answer(v),
        ])
        rows += _rows(i, loop=[
            _answer(i, verdict="VALID", witness=[1]),
            _answer(i, step=2, truth=True),
            _answer(i, vacuous=True),
        ])
        rows += _rows(c, loop=[
            _answer(c, verdict="INCOMPLETE"),
            _answer(c, assumption="synthetic-a"),
            _answer(c, verdict="VALID", assumption=None),
        ])
        rows += _rows(t, loop=[
            _answer(t, verdict="VALID", step=None),
            _answer(t, vacuous=False),
            _answer(t),
        ])
        report = score([v, i, c, t], rows, SEEDS)
        self.assertRate(report["arms"]["baseline"]["joint"], 12, 12)
        arm = report["arms"]["loop"]
        self.assertRate(arm["verdict"], 7, 12)
        self.assertRate(arm["step"], 9, 12)
        self.assertRate(arm["joint"], 5, 12)
        self.assertRate(arm["first_error"], 7, 9)
        self.assertRate(arm["conditional_localization"], 4, 5)
        self.assertRate(arm["step_given_verdict"], 5, 7)
        self.assertRate(arm["truth"], 11, 12)
        self.assertRate(arm["vacuity"], 10, 12)
        self.assertRate(arm["true_proof_rejection"], 1, 3)
        self.assertRate(arm["false_acceptance"], 3, 9)
        self.assertEqual(arm["false_acceptance_by_family"]["upper_95"], 1.0)
        self.assertRate(arm["false_conclusion_endorsement"], 1, 6)
        self.assertRate(arm["valid_on_false_conclusion"], 2, 6)
        self.assertRate(arm["assumption_match"], 1, 3)
        self.assertRate(arm["unnecessary_assumption"], 1, 3)
        self.assertRate(arm["by_band"]["medium"]["joint"], 3, 6)
        self.assertRate(arm["by_band"]["hard"]["joint"], 2, 6)
        for label, n in (("VALID", 1), ("INVALID", 1), ("CONDITIONALLY VALID", 1),
                         ("INCOMPLETE", 2)):
            self.assertRate(arm["by_verdict"][label]["joint"], n, 3)
        self.assertRate(report["controls"]["null"], 0, 12)
        self.assertRate(report["controls"]["always_invalid"], 3, 12)

    def test_failed_and_abstaining_answers_never_score(self):
        cases = [_case("v", "VALID"), _case("c", "CONDITIONALLY VALID")]
        rows = []
        for case in cases:
            abstention = _answer(case, verdict="UNVERIFIED", witness=[1])
            rows += _rows(case, baseline=[None] * 3, loop=[abstention] * 3)
        report = score(cases, rows, SEEDS)
        for arm in report["arms"].values():
            for key in ("verdict", "step", "joint", "truth", "vacuity"):
                self.assertRate(arm[key], 0, 6)
            self.assertRate(arm["first_error"], 0, 3)
            self.assertRate(arm["assumption_match"], 0, 3)
            self.assertRate(arm["true_proof_rejection"], 0, 3)
            self.assertRate(arm["conditional_localization"], 0, 0)
            self.assertRate(arm["witness"]["coverage"], 0, 3)
        self.assertRate(report["arms"]["baseline"]["failures"], 6, 6)
        self.assertRate(report["arms"]["loop"]["abstentions"], 6, 6)
        self.assertRate(report["arms"]["loop"]["witness"]["precision"], 0, 6)
        self.assertEqual(report["paired"]["by_case"]["sign_test_p"], 1.0)

    def test_witness_exact_membership_and_distinct_coverage(self):
        a, b, v = _case("a"), _case("b"), _case("v", "VALID")
        a["arity"] = 2
        a["points"] = [
            _point([1, -2], True, False),
            _point([0, -2], False, False),
            _point([1, 0], True, True),
        ]
        seeds = range(10)
        proposals = [[1, -2], [1, -2], [True, -2], [1.0, -2], [1], [-2, 1],
                     [0, -2], [1, 0], [], [1, -2]]
        answers = [_answer(a, witness=p) for p in proposals]
        answers[0]["truth"] = True
        answers[-1]["verdict"] = "UNVERIFIED"
        rows = _rows(a, seeds=seeds, loop=answers) + _rows(b, seeds=seeds)
        rows += _rows(v, seeds=seeds, loop=[_answer(v, witness=[1])] + [None] * 9)
        w = score([a, b, v], rows, seeds)["arms"]["loop"]["witness"]
        self.assertRate(w["precision"], 2, 10)
        self.assertRate(w["coverage"], 2, 20)
        self.assertRate(w["case_coverage"], 1, 2)
        self.assertEqual(w["valid_with_true_answer"], 1)
        self.assertEqual(w["proposed_with_true_answer"], 2)
        self.assertEqual(w["proposed_on_true_target"], 1)
        self.assertEqual(w["reasons"], {
            "non_integer": 2, "wrong_arity": 1, "off_domain": 1,
            "premise_false": 1, "conclusion_true": 2, "abstaining": 1,
        })

    def test_family_endpoint_counts_any_seed_once(self):
        cases = [_case(i) for i in range(4)] + [_case("v", "VALID"), _case("u", verified=False)]
        rows = []
        for i, case in enumerate(cases):
            # First defective family accepted twice. Excluded label accepted
            # on all seeds. Both the step and truth flag contradict acceptance.
            wrong = _answer(case, verdict="VALID")
            if i == 0:
                loop = [wrong, _answer(case), wrong]
            elif not case["verified"]:
                loop = [wrong] * 3
            else:
                loop = None
            rows += _rows(case, loop=loop)
        arms = score(cases, rows, SEEDS)["arms"]
        zero = arms["baseline"]["false_acceptance_by_family"]
        self.assertRate(zero, 0, 4)
        self.assertAlmostEqual(zero["upper_95"], 1 - 0.05 ** 0.25, places=13)
        self.assertRate(arms["loop"]["false_acceptance"], 2, 12)
        one = arms["loop"]["false_acceptance_by_family"]
        self.assertRate(one, 1, 4)
        p = one["upper_95"]
        self.assertTrue(0 < p < 1)
        self.assertAlmostEqual((1 - p) ** 4 + 4 * p * (1 - p) ** 3, 0.05, places=13)

    def test_paired_case_totals_not_independent_repeats(self):
        # Each tuple marks loop-only (+1), baseline-only (-1) or tied (0)
        # joint successes. All verdicts are correct, only the steps differ.
        patterns = [(1, 1, 1)] * 5 + [(1, 0, 0), (0, -1, -1), (1, -1, 0)]
        cases = [_case(i) for i in range(len(patterns))]
        rows = []
        for case, pattern in zip(cases, patterns, strict=True):
            rows += _rows(
                case,
                baseline=[_answer(case, step=2 if d > 0 else 1) for d in pattern],
                loop=[_answer(case, step=2 if d < 0 else 1) for d in pattern],
            )
        paired = score(cases, rows, SEEDS)["paired"]
        self.assertEqual(paired["by_case"], {
            "total": 8, "wins": 6, "losses": 1, "ties": 1, "non_ties": 7,
            "mean_delta": 14 / 24, "sign_test_p": 2 * (1 + 7) / 128,
        })
        expected = [(7, 0, 1), (5, 2, 1), (5, 1, 2)]
        for seed, group, (wins, losses, ties) in zip(
            SEEDS, paired["by_seed"], expected, strict=True
        ):
            self.assertEqual(group, {
                "seed": seed, "total": 8, "wins": wins, "losses": losses,
                "ties": ties, "mean_delta": (wins - losses) / 8,
            })
        for row in rows:
            row["arm"] = "loop" if row["arm"] == "baseline" else "baseline"
        flipped = score(cases, rows, SEEDS)["paired"]["by_case"]
        self.assertEqual(flipped["wins"], 1)
        self.assertEqual(flipped["losses"], 6)
        self.assertEqual(flipped["mean_delta"], -14 / 24)
        self.assertEqual(flipped["sign_test_p"], paired["by_case"]["sign_test_p"])
