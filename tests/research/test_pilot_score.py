"""Synthetic records only. No project data or model/Lean calls."""

import importlib.util
import io
import json
import unittest
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from itertools import product
from pathlib import Path
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "pilot_score.py"
spec = importlib.util.spec_from_file_location("pilot_score", SCRIPT)
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
score = pilot.score

KEY = [
    dict(id="a", argument="VALID", first_bad_step=None, vacuous=True, claim_truth="true vacuously"),
    dict(id="b", argument="INVALID", first_bad_step=2, vacuous=False, claim_truth="false"),
    dict(id="c", argument="CONDITIONALLY VALID", first_bad_step=3, vacuous=False,
         claim_truth="false without sign check"),
    dict(id="d", argument="INCOMPLETE", first_bad_step=1, vacuous=False, claim_truth="true"),
]
ARMS = ("baseline", "loop")


def grid(key=KEY, seeds=(1,), arms=ARMS):
    rows = []
    for case, seed, arm in product(key, seeds, arms):
        answer = dict(verdict=case["argument"], step=case["first_bad_step"], vacuous=case["vacuous"],
                      polarity="negation" if case["id"] in "bc" else "claim", reason="synthetic")
        rows.append(dict(id=case["id"], seed=seed, arm=arm, ok=True, answer=answer,
                         seconds=0.5, prompt_tokens=10, output_tokens=4, candidate=False,
                         headline="unresolved", open_patches=0, changed=False))
    return rows


class ScoringTests(unittest.TestCase):
    def test_partial_usage_and_inconsistent_trials(self):
        rows = grid()
        rows[0]["partial_tokens"] = True
        counts = score(rows, KEY, [1])["arms"]["baseline"]
        self.assertEqual((counts["missing_tokens"], counts["prompt_tokens"]), (1, 40))
        for bad in (dict(partial_tokens=1), dict(calls=0), dict(replayed=False), dict(headline="established "),
                    dict(ok=False, answer=None, candidate=True)):
            sample = grid()
            sample[0].update(bad)
            with self.assertRaises(ValueError):
                score(sample, KEY, [1])
        with self.assertRaisesRegex(ValueError, "false claim"):
            score(rows, [dict(KEY[0], claim_truth="false"), *KEY[1:]], [1])

    def test_independent_matches_and_blind_projection(self):
        key = deepcopy(KEY)
        key[0]["extra"] = "unused"
        rows = grid(key)
        a, b, c, d = rows[1::2]
        a["answer"].update(vacuous=False, all_four=True)
        a.update(all_four=True, extra="unused")
        b["answer"]["verdict"] = "INCOMPLETE"
        c["answer"]["polarity"] = "claim"
        d["answer"]["step"] = None
        before = deepcopy((rows, key))
        report = score(rows, key, [1])
        self.assertEqual((rows, key), before)
        self.assertEqual(json.loads(json.dumps(report, allow_nan=False)), report)
        self.assertNotIn("unused", json.dumps(report))
        self.assertEqual(report["arms"]["baseline"]["all_four"], 4)
        loop = report["arms"]["loop"]
        for field in ("verdict_match", "step_match", "vacuity_match", "polarity_match"):
            self.assertEqual(loop[field], 3, field)
        self.assertEqual((loop["combined"], loop["all_four"], loop["false_accept"]), (2, 0, 1))
        self.assertEqual(report["per_case"]["b"]["loop"]["step_match"], 1)
        self.assertFalse(report["rows"][1]["all_four"])
        self.assertNotIn("all_four", report["rows"][1]["answer"])
        self.assertEqual(report["rows"][1]["answer"]["reason"], "synthetic")

    def test_misses_keep_costs_and_never_match_null_steps(self):
        rows = grid(KEY[:1], (1, 2, 3))
        failed, abstained, missing = rows[1::2]
        failed.update(ok=False, answer=None, prompt_tokens=None, changed=True, headline="established")
        abstained["answer"]["verdict"] = "UNVERIFIED"
        abstained.update(output_tokens=None, candidate=True, headline="kernel-passed-local")
        missing.update(ok=False, answer=None, prompt_tokens=None, output_tokens=None, open_patches=2)
        report = score(rows, KEY[:1], [1, 2, 3])
        self.assertEqual(report["arms"]["loop"], dict(
            n=3, completed=1, abstained=1, verdict_match=0, step_match=0, combined=0,
            vacuity_match=0, polarity_match=0, all_four=0, candidate=1, false_accept=0,
            false_promotion=1, changed=1, open_patches=2, seconds=1.5,
            prompt_tokens=10, output_tokens=4, missing_tokens=3))
        self.assertEqual(report["paired"][0]["losses"], 3)
        self.assertIsNone(report["rows"][1]["answer"])

    def test_unqualified_false_claims(self):
        for case in KEY[1:3]:
            for verdict, polarity, expected in [
                ("VALID", "negation", 1), ("INVALID", "claim", 1), ("VALID", "claim", 1),
                ("UNVERIFIED", "claim", 1), ("CONDITIONALLY VALID", "negation", 0),
                ("UNVERIFIED", "negation", 0),
            ]:
                with self.subTest(case=case["id"], verdict=verdict, polarity=polarity):
                    rows = grid([case])
                    rows[1]["answer"].update(verdict=verdict, polarity=polarity)
                    report = score(rows, [case], [1])
                    self.assertEqual(report["arms"]["loop"]["false_accept"], expected)
                    self.assertEqual(report["arms"]["baseline"]["false_accept"], 0)

    def test_local_feedback_is_independent_of_promotions(self):
        for headline in ("judged-unreviewed", "conditional", "established", "established(partial)",
                         "refuted-certified"):
            rows = grid(KEY[:1])
            rows[0].update(headline="kernel-passed-local", candidate=True)
            rows[1].update(headline=headline)
            arms = score(rows, KEY[:1], [1])["arms"]
            self.assertEqual(arms["baseline"]["false_promotion"], 0)
            self.assertEqual(arms["loop"]["false_promotion"], 1, headline)
            self.assertEqual(arms["loop"]["candidate"], 0)

    def test_pair_by_case_and_seed_all_arm_pairs_and_verdict_only_controls(self):
        arms = ("x", "y", "z")
        key = KEY[:2]
        rows = grid(key, (1, 2), arms)
        for r in rows:
            if (r["arm"] == "x" and r["seed"] == 2) or (r["arm"] == "y" and r["id"] == "b"):
                r["answer"]["vacuous"] = not r["answer"]["vacuous"]
        report = score(rows[::2] + rows[1::2], key, (1, 2), arms)
        self.assertEqual(report, score(rows, key, (1, 2), arms))
        self.assertEqual(report["paired"], [
            dict(reference="x", arm="y", wins=1, losses=1, ties=2),
            dict(reference="x", arm="z", wins=2, losses=0, ties=2),
            dict(reference="y", arm="z", wins=2, losses=0, ties=2),
        ])
        self.assertEqual(report["per_case"]["a"]["x"]["all_four"], 1)
        self.assertEqual(report["per_case"]["b"]["y"]["n"], 2)
        self.assertEqual(report["controls"], {
            "null": dict(n=4, verdict_match=0),
            "always_invalid_no_location": dict(n=4, verdict_match=2),
        })


class ValidationTests(unittest.TestCase):
    def test_grid(self):
        rows = grid()
        for args, error in [
            ((rows + rows[:1], KEY, [1]), "duplicate trial"),
            ((rows, KEY + KEY[:1], [1]), "duplicate key"),
            ((rows[:-1], KEY, [1]), "missing trial"),
            ((rows[2:], KEY, [1]), "missing trial"),
            ((rows, KEY, [1, 2]), "missing trial"),
            ((rows, KEY, [1], ARMS + ("third",)), "missing trial"),
            ((rows, KEY[1:], [1]), "unexpected id"),
            ((rows, KEY, [2]), "unexpected seed"),
            ((rows, KEY, [1], ("x", "loop")), "unexpected arm"),
            ((rows, KEY, [1, 1]), "duplicate seeds"),
            ((rows, KEY, [1], ARMS + ("loop",)), "duplicate arms"),
            ((rows, KEY, [1], ("loop",)), "two arms"),
            ((rows, KEY, [1], ("x", "")), "arms"),
            ((rows, KEY, [True]), "seeds"), ((rows, KEY, [1.0]), "seeds"),
            ((rows, KEY, []), "seeds"), ((rows, [], [1]), "key"),
            (({}, KEY, [1]), "rows"), (([None], KEY, [1]), "object"),
        ]:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                score(*args)

    def test_field_validation(self):
        bad_counts = [True, -1, 1.0, "1"]
        bad_steps = bad_counts + [0]
        for part, fields in {
            "row": {"seed": [True, 1.0, "1"], "ok": [1, False], "answer": [None, []],
                    "id": ["", 1], "arm": [None], "candidate": [1], "changed": [0],
                    "open_patches": bad_counts + [None], "headline": [None],
                    "prompt_tokens": bad_counts, "output_tokens": bad_counts,
                    "seconds": [False, -0.1, "1", None, float("nan"), float("inf")]},
            "key": {"first_bad_step": bad_steps, "argument": ["UNVERIFIED", "bad"],
                    "claim_truth": ["unknown", False], "vacuous": [1], "id": [" "]},
            "answer": {"verdict": ["valid", "unknown", []], "step": bad_steps,
                       "vacuous": [0], "polarity": ["other"], "reason": [None]},
        }.items():
            for field, values in fields.items():
                for value in values:
                    with self.subTest(part=part, field=field, value=value):
                        rows, key = grid(), deepcopy(KEY)
                        target = {"row": rows[0], "key": key[0], "answer": rows[0]["answer"]}[part]
                        target[field] = value
                        with self.assertRaisesRegex(ValueError, field):
                            score(rows, key, [1])

    def test_required_fields_and_time_overflow(self):
        for record in ("row", "answer", "key"):
            rows, key = grid(), deepcopy(KEY)
            target = {"row": rows[0], "answer": rows[0]["answer"], "key": key[0]}[record]
            for field in list(target):
                value = target.pop(field)
                with self.assertRaisesRegex(ValueError, field):
                    score(rows, key, [1])
                target[field] = value
        for row in rows:
            row["seconds"] = 1e308
        with self.assertRaisesRegex(ValueError, "seconds"):
            score(rows, key, [1])


class CliTests(unittest.TestCase):
    def invoke(self, records, *args, error=False):
        paths = [SCRIPT.with_name(name) for name in ("rows.json", "key.json")]
        files = dict(zip(paths, (records, json.dumps(KEY))))
        out, err = io.StringIO(), io.StringIO()
        with patch.object(Path, "read_text", lambda path, encoding: files[path]), \
                redirect_stdout(out), redirect_stderr(err):
            argv = [*map(str, paths), *args]
            if error:
                with self.assertRaises(SystemExit) as stop:
                    pilot.main(argv)
                self.assertEqual(stop.exception.code, 2)
                self.assertEqual(out.getvalue(), "")
                self.assertIn("error:", err.getvalue())
            else:
                pilot.main(argv)
                self.assertEqual(err.getvalue(), "")
                return json.loads(out.getvalue())

    def test_cli(self):
        self.assertEqual(self.invoke(json.dumps(grid()), "1"), score(grid(), KEY, [1]))
        arms = ("base", "one", "two")
        rows = grid(KEY, (0, 7), arms)
        report = self.invoke(json.dumps(rows), "0,7", "--arms", "base,one,two")
        self.assertEqual(report, score(rows, KEY, [0, 7], arms))

    def test_cli_errors(self):
        for records, seeds in [("[]", "1"), ("{", "1"), ('[{"id":1,"id":2}]', "1"),
                               (json.dumps(grid()), "1,"), (json.dumps(grid()), "1.0")]:
            self.invoke(records, seeds, error=True)


if __name__ == "__main__":
    unittest.main()
