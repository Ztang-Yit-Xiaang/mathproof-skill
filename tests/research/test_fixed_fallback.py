"""Fixed and guided continuations share requests but can execute different tactics."""
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import test_formal_pilot as fixture
from test_continuation import GOAL, REPORT, pilot, pilot_verify
from test_goal_tactics import attempt
from test_preservation import key, report
from test_proof_floor import floor, ITEM
from mathproof_core import lean_try


def fixed(name="synthetic", success=False):
    return dict(attempt("fixed", name, success),
                choice=dict(proposed="simp_all", route="nlinarith", rule="fixed"))


def score(*rows):
    checks = {r["candidate"]: dict(report(True), name=r["id"]) for r in rows if r["candidate"]}
    return floor.preservation(rows, checks, "fallback")


class FixedTests(unittest.TestCase):
    def test_control_is_blind_to_goal_and_avoids_every_repeat(self):
        for prefix in pilot.TACTICS:
            for proposal in pilot.TACTICS:
                fallback = "grind" if prefix == "nlinarith" else "nlinarith"
                route, rule = (fallback, "fixed") if prefix == proposal else (proposal, "model")
                for detail in ("⊢ 1 = 1", "n : ℕ\n⊢ n = 2", "⊢ P", "⊢ P\n⊢ Q", None):
                    self.assertEqual(pilot.decision("fixed", prefix, proposal, detail),
                                     dict(proposed=proposal, route=route, rule=rule))
        for prefix, proposal in (("sorry", "sorry"), ("sorry", "ring"), ("omega", "sorry")):
            with self.assertRaises(ValueError):
                pilot.decision("fixed", prefix, proposal, "⊢ 0 = 0")

    def test_reduced_imports_cover_formal_statement_tokens(self):
        for token, module in (("Nat.ofDigits", "Data.Nat.Digits.Defs"),
                              ("[MOD", "Data.Nat.ModEq"), ("ℕ+", "Data.PNat.Basic"),
                              ("Irreducible", "Algebra.Group.Irreducible.Defs"),
                              ("IsMinOn", "Order.Filter.Extr"), ("Complex.I", "Basic.Complex.Basic")):
            self.assertIn(f"import Mathlib.{module}\n", pilot.formal_imports(token))

    def test_balanced_order_and_frozen_control(self):
        items, expected = [], []
        for group in floor.source.GROUPS:
            names = [f"{group}item{i}" for i in range(4)]
            first = sorted(names, key=lambda n: key("BM-003/fallback/v1/" + n))[:2]
            for name in names:
                items.append(dict(ITEM, name=name, stratum=group,
                                  theorem=ITEM["theorem"].replace("synthetic", name)))
                arms = ("guided", "fixed") if name in first else ("fixed", "guided")
                expected.extend([[name, 58, arm] for arm in arms])
        with patch.object(floor.source, "sample", return_value=items), \
                patch.object(pilot, "manifest", return_value=dict(sha256={})):
            plan, _, jobs, _ = floor.design(b"synthetic", floor.HERE, 5, "fallback")
        self.assertEqual(plan["order"], expected)
        self.assertEqual([[c["id"], seed, arm] for c, seed, arm in jobs], expected)
        self.assertEqual(plan["experiment"], "fallback")
        self.assertIn("nlinarith", plan["control"])
        self.assertIn("grind", plan["control"])
        self.assertIn("numeric", plan["selector"])
        self.assertIn("changed choice", plan["success"])
        self.assertEqual(plan["selection"], "latest-verified")

    def test_control_worker_and_replay_preserve_the_original_proposal(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, requests, _), \
                patch.object(fixture, "FINAL", dict(fixture.FINAL, route="linarith")):
            case = dict(fixture.CASE, claim=fixture.CASE["claim"] + " := by")
            item = dict(name=case["id"], theorem=case["claim"], stratum="other",
                        prop=floor.source.proposition("toy", case["claim"]))
            jobs = [(case, 58, arm) for arm in ("fixed", "guided")]
            args = SimpleNamespace(run=Path(tmp), pin=key("plan"))
            residual = dict(REPORT, errors=[dict(GOAL, message="⊢ 2 + 3 = 5")])
            lean_try.try_file.side_effect = [residual, dict(REPORT, errors=[])] * 2
            rows = []
            for case, seed, arm in jobs:
                path = args.run / f"toy-58-{arm}"
                row = pilot.trajectory(path, case, item["prop"], arm, seed, config, pilot.WALL)
                floor.write_new(path / "row.json", row)
                raw = json.loads((path / "raw.json").read_bytes())
                self.assertEqual(raw["outputs"][2]["answer"]["route"], "linarith")
                rows.append(row)
            self.assertEqual(requests[:3], requests[3:])
            file = args.run / "complete.json"
            floor.write_new(file, dict(plan=args.pin, rows=rows, seconds=sum(r["seconds"] for r in rows)))
            args.receipt = pilot.digest(file.read_bytes())
            with patch.object(floor, "pinned", return_value=({}, config, jobs, {"toy": item})):
                _, proofs, attempts = floor.replay(args)
            self.assertEqual(len(proofs), 2)
            for row, route, rule in zip(attempts, ("nlinarith", "norm_num"), ("fixed", "numeric"), strict=True):
                self.assertEqual(row["choice"], dict(proposed="linarith", route=route, rule=rule))
                self.assertIn(f"  linarith\n  all_goals {route}\n".encode(), proofs[row["candidate"]][1])
            self.assertEqual(score(*attempts)["changed_choices"], ["toy"])
            forged = dict(rows[0], choice=rows[1]["choice"])
            with self.assertRaises(ValueError):
                pilot_verify.verify_row(args.run / "toy-58-fixed", case, item["prop"],
                                        "fixed", 58, config, forged, set())

    def test_verified_draft_kept_when_revision_fails_without_a_partial(self):
        with fixture.FormalPilotTests().workers(bad_tactic="omega") as (tmp, config, _, _):
            args = Path(tmp) / "fixed", fixture.CASE, fixture.TARGET, "fixed", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            pilot_verify.verify_row(*args, row, set())
            self.assertIsNone(row["choice"])
            self.assertIsNone(row["prefix"])
            self.assertIsNone(row["pair_key"])
            self.assertIsNotNone(row["draft"])

    def test_agreement_is_about_execution_even_after_different_overrides(self):
        guided = attempt("guided", success=True)
        result = score(guided, fixed())
        self.assertTrue(result["guidance_met"])
        self.assertEqual(result["guided_wins"], ["synthetic"])
        same = dict(guided, choice=dict(proposed="simp_all", route="nlinarith", rule="repeat"))
        result = score(fixed(), same)
        self.assertEqual(result["matched"], ["synthetic"])
        self.assertFalse(result["changed_choices"] or result["guidance_met"])
        result = score(guided, fixed(), fixed("b", True), attempt("guided", "b"))
        self.assertEqual(result["comparison"]["losses"], 1)
        self.assertFalse(result["guidance_met"])

    def test_different_requests_prefixes_or_proposals_do_not_match(self):
        guided = attempt("guided", success=True)
        for change in (dict(pair_key=key("elsewhere")),
                       dict(prefix="omega", partial="omega", choice=dict(
                           proposed="simp_all", route="simp_all", rule="model")),
                       dict(choice=dict(proposed="ring", route="ring", rule="model"))):
            result = score(dict(fixed(), **change), guided)
            self.assertEqual(result["comparison"]["wins"], 1)
            self.assertFalse(result["matched"] or result["guidance_met"])

    def test_forged_control_or_wrong_comparison_rejected(self):
        guided = attempt("guided", success=True)
        for route, rule in (("simp_all", "model"), ("grind", "fixed"), ("norm_num", "numeric"),
                            ("nlinarith", "repeat"), ("nlinarith", "model")):
            with self.subTest(route=route, rule=rule), self.assertRaises(ValueError):
                score(dict(fixed(), choice=dict(proposed="simp_all", route=route, rule=rule)), guided)
        with self.assertRaises(ValueError):
            score(attempt("free"), guided)
        with self.assertRaises(ValueError):
            floor.preservation([fixed(), guided], {}, "fallback")
