"""Goal-guided continuation uses only the draft feedback and menu choices."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import test_formal_pilot as fixture
from test_continuation import REPORT, GOAL, pilot, pilot_verify
from test_preservation import key, report
from test_proof_floor import floor, ITEM
from mathproof_core import lean_try
from mathproof_core.ledger import Ledger


class SelectorTests(unittest.TestCase):
    def test_closed_relation_ignores_context(self):
        for goal in ("1 - 5 ^ 2 + -(3 * 5) = -39", "2 ≠ 3", "(7 : ℕ) % 3 < 4", "1 / 2 ≤ 3"):
            with self.subTest(goal=goal):
                self.assertEqual(pilot.guided_route("simp_all", "linarith", "n : ℕ\n⊢ " + goal),
                                 ("norm_num", "numeric"))

    def test_no_numeric_override_outside_one_visible_arithmetic_goal(self):
        for detail in ("h : 1 = 1\n⊢ n = 2", "⊢ f 1 = 2", "⊢ 2 = 2\n⊢ True",
                       "⊢ 3 = 3\n  ∧ x = x", "⊢ 3 = 3\n  sorry", "⊢ True",
                       "⊢ 4 = 4\ncase b\n⊢ 5 = 5", "x" * 692 + "\n⊢ 1 = 1"):
            with self.subTest(detail=detail):
                self.assertEqual(pilot.guided_route("simp_all", "ring", detail), ("ring", "model"))

    def test_repeated_choice_yields_a_different_menu_tactic(self):
        for prefix in pilot.TACTICS:
            for detail in ("⊢ 2 = 2", "⊢ n = m", "n : ℕ\n⊢ n ≤ 3", "⊢ P", "⊢ True\n⊢ False"):
                route, rule = pilot.guided_route(prefix, prefix, detail)
                self.assertIn(route, pilot.TACTICS)
                self.assertNotEqual(route, prefix)
                self.assertIn(rule, ("numeric", "repeat"))

    def test_repeat_fallback_depends_on_the_residual(self):
        for detail, expected in (("n : ℕ\n⊢ n < 7", "omega"), ("⊢ x ^ 2 = 4", "nlinarith"),
                                 ("⊢ P x", "grind"), ("⊢ P x\n⊢ Q", "grind")):
            self.assertEqual(pilot.guided_route("simp_all", "simp_all", detail), (expected, "repeat"))

    def test_feedback_includes_geometry_and_divisor_definitions(self):
        imports = pilot.formal_imports("Affine.Triangle EuclideanSpace EuclideanGeometry.angle Nat.divisors")
        for module in ("Analysis.InnerProductSpace.PiL2", "LinearAlgebra.AffineSpace.Simplex.Basic",
                       "Geometry.Euclidean.Angle.Unoriented.Affine", "NumberTheory.Divisors"):
            self.assertIn(f"import Mathlib.{module}\n", imports)

    def test_unsafe_proposal_cannot_be_hidden_by_an_override(self):
        for args in (("sorry", "linarith"), ("omega", "linarith\n  sorry"), ("simp_all", True)):
            with self.assertRaises(ValueError):
                pilot.guided_route(*args, "⊢ 1 = 1")


class GoalWorkerTests(unittest.TestCase):
    def test_same_requests_distinct_checked_sources_and_replay(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, jobs, attempts):
            error = dict(GOAL, message="unsolved goals\nx : ℝ\n⊢ 2 + 3 = 5")

            def feedback(path, *_):
                attempts.append(path.read_text())
                return dict(REPORT, errors=[error] if len(attempts) % 2 else [])

            lean_try.try_file.side_effect = feedback
            matches = []
            for arm, expected, rule in (("free", "omega", "model"), ("guided", "norm_num", "numeric")):
                folder = Path(tmp) / arm
                args = folder, fixture.CASE, fixture.TARGET, arm, 58, config
                row = pilot.trajectory(*args, pilot.WALL)
                self.assertTrue(row["candidate"])
                self.assertEqual(row["choice"], dict(proposed="omega", route=expected, rule=rule))
                self.assertEqual((row["partial"], row["prefix"]), ("linarith", "linarith"))
                matches.append(row["pair_key"])
                self.assertEqual(row["answer"]["route"], expected)
                self.assertEqual(json.loads((folder / "raw.json").read_text())["outputs"][2]["answer"],
                                 fixture.FINAL)
                _, proof = pilot_verify.verify_row(*args, row, set())
                suffix = "  linarith\n  all_goals " + expected + "\n"
                self.assertTrue(attempts[-1].endswith(suffix))
                self.assertTrue(proof.decode().endswith(suffix))
                self.assertNotIn(b"sorry", proof)
                for change in ({"choice": None}, {"pair_key": "f"*64}, {"prefix": None}):
                    with self.assertRaises(ValueError):
                        pilot_verify.verify_row(*args, {**row, **change}, set())
                ledger = Ledger(folder / "ledger")
                events = ledger.read()
                raw = json.loads((folder / "raw.json").read_text())
                # Even if the edited raw copy agrees with its transcript,
                # recompute the decision on the independently recorded prefix.
                receipt = next(e for e in reversed(events) if e["kind"] == "agent_run")
                reply = raw["outputs"][2]
                reply["choice"]["proposed"] = "ring"
                receipt["data"]["transcript_ref"] = ledger.put_artifact(pilot.encode(reply).encode())
                with self.assertRaisesRegex(ValueError, "wrong tactic choice"):
                    pilot_verify.receipt_data(pilot.Trial(*args[1:5], ledger, config), raw, events, set())
                events = ledger.read()
                proof_event = next(e for e in reversed(events) if e["kind"] == "informal_proof")
                proof_event["data"]["choice"]["proposed"] = "ring"
                raw = json.loads((folder / "raw.json").read_text())
                with self.assertRaises(ValueError):
                    pilot_verify.receipt_data(pilot.Trial(*args[1:5], ledger, config), raw, events, set())
            self.assertEqual(jobs[:3], jobs[3:])
            self.assertIn("Keep the draft tactic.", jobs[2]["prompt"])
            self.assertEqual(len(matches[0]), 64)
            self.assertEqual(matches[0], matches[1])

    def test_no_partial_no_intervention_even_if_the_first_tactic_failed(self):
        for fails in ("linarith", "omega"):
            with fixture.FormalPilotTests().workers(bad_tactic=fails) as (tmp, config, jobs, attempts):
                for arm in ("free", "guided"):
                    args = Path(tmp) / arm, fixture.CASE, fixture.TARGET, arm, 58, config
                    row = pilot.trajectory(*args, pilot.WALL)
                    pilot_verify.verify_row(*args, row, set())
                    self.assertIsNone(row["choice"])
                    self.assertIsNone(row["pair_key"])
                    self.assertIsNone(row["prefix"])
                    self.assertEqual(row["answer"], fixture.FINAL)
                    self.assertEqual(row["draft"] is not None, fails == "omega")
                self.assertEqual(attempts[:2], attempts[2:])

    def test_stop_timer_must_match_the_worker_and_outer_clocks(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            folder = Path(tmp) / "guided"
            args = folder, fixture.CASE, fixture.TARGET, "guided", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            ledger = Ledger(folder / "ledger")
            original = ledger.read()
            stop = original[-1]
            for used, floor_seconds in ((-1, None), (481, None), (481, 481), (0, 0),
                                        (True, True), (row["seconds"] + 1, row["seconds"] + 1)):
                data = dict(stop["data"], budget=dict(stop["data"]["budget"], seconds_used=used))
                if floor_seconds is not None:
                    data["wall_floor"] = floor_seconds
                changed = dict(stop, data=data)
                changed["hash"] = Ledger.event_hash(changed)
                events = [*original[:-1], changed]
                ledger.events_path.write_text("".join(
                    json.dumps(e, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
                    for e in events))
                self.assertTrue(ledger.verify().ok)
                with self.subTest(used=used, floor=floor_seconds), self.assertRaises(ValueError):
                    pilot_verify.verify_row(*args, row, set())

    def test_paired_proposals_reach_the_gate_via_the_receipts(self):
        # Exercise the handoff from worker transcripts to nominated original
        # declarations. The mock supplies only the registered design and Lean.
        from types import SimpleNamespace

        with fixture.FormalPilotTests().workers() as (tmp, config, requests, _):
            case = dict(fixture.CASE, claim=fixture.CASE["claim"] + " := by")
            item = dict(name=case["id"], theorem=case["claim"], prop=floor.source.proposition("toy", case["claim"]), stratum="other")
            jobs = [(case, 58, arm) for arm in pilot.GOAL_ARMS]
            args = SimpleNamespace(run=Path(tmp), pin=key("plan"))
            unfinished = dict(REPORT, errors=[dict(GOAL, message="⊢ 2 + 3 = 5")])
            lean_try.try_file.side_effect = [unfinished, dict(REPORT, errors=[])] * 2
            rows = []
            for case, seed, arm in jobs:
                path = args.run / f"toy-58-{arm}"
                row = pilot.trajectory(path, case, item["prop"], arm, seed, config, pilot.WALL)
                rows.append(row)
                floor.write_new(path / "row.json", row)
            file = args.run / "complete.json"
            floor.write_new(file, dict(plan=args.pin, rows=rows, seconds=sum(r["seconds"] for r in rows)))
            args.receipt = pilot.digest(file.read_bytes())
            with patch.object(floor, "pinned", return_value=({}, config, jobs, {"toy": item})):
                _, proofs, attempts = floor.replay(args)
            self.assertEqual(len(proofs), 2)
            expected_key = key(json.dumps([[key(pilot.encode(r)) for r in requests[:3]], "omega"]))
            for attempt, route in zip(attempts, ("omega", "norm_num"), strict=True):
                self.assertEqual(attempt["pair_key"], expected_key)
                self.assertEqual(attempt["choice"]["route"], route)
                _, source = proofs[attempt["candidate"]]
                self.assertIn(f"  all_goals {route}\n".encode(), source)
            self.assertEqual(score(*attempts)["matched"], ["toy"])

    def test_failed_extension_uses_actual_tactic_in_diagnostic(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            lean_try.try_file.side_effect = None
            lean_try.try_file.return_value = dict(REPORT, errors=[dict(GOAL, message="⊢ 1 = 2")])
            args = Path(tmp) / "guided", fixture.CASE, fixture.TARGET, "guided", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            self.assertEqual(row["choice"]["route"], "norm_num")
            self.assertFalse(row["candidate"])
            self.assertIsNone(pilot_verify.verify_row(*args, row, set()))


def attempt(arm, name="synthetic", success=False):
    rule, tactic = ("numeric", "norm_num") if arm == "guided" else ("model", "simp_all")
    return dict(id=name, arm=arm, partial="simp_all", prefix="simp_all", draft=None,
                choice=dict(proposed="simp_all", rule=rule, route=tactic), pair_key=key(name),
                candidate=key(name + arm) if success else None)


def score(*rows):
    checks = {r["candidate"]: dict(report(True), name=r["id"]) for r in rows if r["candidate"]}
    return floor.preservation(rows, checks, "goals")


class GoalScoringTests(unittest.TestCase):
    def setUp(self):
        self.free = attempt("free")
        self.guided = attempt("guided", success=True)

    def test_pins_design_and_order(self):
        items = []
        expected = []
        for group in floor.source.GROUPS:
            names = [f"{group}item{i}" for i in range(4)]
            first = sorted(names, key=lambda name: key("BM-003/goals/v1/" + name))[:2]
            for name in names:
                items.append(dict(ITEM, name=name, stratum=group,
                                  theorem=ITEM["theorem"].replace("synthetic", name)))
                arms = ("guided", "free") if name in first else ("free", "guided")
                expected.extend([[name, 58, arm] for arm in arms])
        with patch.object(floor.source, "sample", return_value=items), \
                patch.object(pilot, "manifest", return_value=dict(sha256={})):
            plan, _, jobs, _ = floor.design(b"synthetic", floor.HERE, 4, "goals")
        self.assertEqual(plan["order"], expected)
        self.assertEqual([[c["id"], s, a] for c, s, a in jobs], expected)
        self.assertEqual(plan["sample_block"], 4)
        self.assertEqual(plan["experiment"], "goals")
        self.assertIn("numeric", plan["selector"])
        self.assertIn("changed choice", plan["success"])
        self.assertEqual(plan["selection"], "latest-verified")

    def test_win_requires_a_changed_choice_on_same_requests(self):
        result = score(self.guided, self.free)
        self.assertTrue(result["guidance_met"])
        self.assertFalse(result["comparison"]["margin_met"])
        for k in ("matched", "changed_choices", "guided_wins"):
            self.assertEqual(result[k], ["synthetic"])
        for change in (dict(prefix="omega", partial="omega"), dict(pair_key=key("different")),
                       dict(choice=dict(proposed="omega", route="omega", rule="model"))):
            other = score({**self.free, **change}, self.guided)
            self.assertEqual(other["matched"], [])
            self.assertEqual(other["comparison"]["wins"], 1)
            self.assertFalse(other["guidance_met"])

    def test_identical_action_and_lost_pairs(self):
        free = dict(self.free, choice=dict(proposed="norm_num", route="norm_num", rule="model"))
        guided = dict(self.guided, choice=dict(self.guided["choice"], proposed="norm_num"))
        other = score(free, guided)
        self.assertEqual(other["matched"], ["synthetic"])
        self.assertFalse(other["changed_choices"] or other["guidance_met"])
        other = score(self.free, self.guided, attempt("free", "b", True), attempt("guided", "b"))
        self.assertEqual(other["guided_wins"], ["synthetic"])
        self.assertFalse(other["guidance_met"])
        self.assertEqual(other["comparison"]["losses"], 1)

    def test_rejects_changed_selection_evidence(self):
        for change in (dict(partial=None), dict(prefix=None), dict(pair_key="bad"), dict(choice=None),
                       dict(draft=self.guided["candidate"]),
                       dict(choice=dict(self.guided["choice"], rule="model")),
                       dict(choice=dict(self.guided["choice"], route="ring")),
                       dict(choice=dict(self.guided["choice"], proposed="sorry")),
                       dict(choice=dict(self.guided["choice"], rule="repeat", route="simp_all"))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                score(self.free, {**self.guided, **change})
        with self.assertRaises(ValueError):
            score(dict(self.free, choice=self.guided["choice"]), self.guided)

    def test_failed_check_or_stopped_trial_never_wins(self):
        rows = [self.free, self.guided]
        checks = {self.guided["candidate"]: report(False)}
        result = floor.preservation(rows, checks, "goals")
        self.assertEqual(result["comparison"]["successes"], {"free": 0, "guided": 0})
        self.assertFalse(result["guidance_met"])
        stopped = dict(self.free, choice=None, pair_key=None, prefix=None)
        self.assertFalse(score(stopped, self.guided)["guidance_met"])
