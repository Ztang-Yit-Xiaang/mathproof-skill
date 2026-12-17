"""A partial tactic is a typed prefix, never proof credit on its own."""
import hashlib
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import _paths

sys.path.insert(0, str(_paths.ROOT / "scripts"))
import proof_floor as floor
import pilot_verify
import test_formal_pilot as fixture
import test_proof_floor
from mathproof_core import lean_try
from mathproof_core.ledger import Ledger

pilot = floor.pilot
GOAL = dict(kind="Tactic.unsolvedGoals", message="unsolved goals\n⊢ True")
REPORT = dict(errors=[GOAL], warnings=[], goals=[], environment_error=None)


class ContinuationTests(unittest.TestCase):
    def test_worker_finds_ledger_from_an_isolated_working_directory(self):
        import os
        from mathproof_core import statement

        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            ledger = Ledger.init(Path(os.path.relpath(tmp)) / "relative")
            trial = pilot.Trial(fixture.CASE, fixture.TARGET, "continue", 58, ledger, config)
            actor = dict(context_id="setup", role="cli", kind="self-declared")
            ledger.append("claim_created", trial.claim, dict(kind="lemma", text="toy"), actor)
            statement.record_statement(ledger, trial.claim, "pilot_target", fixture.TARGET, actor=actor)
            _, data = trial.command("test", config["model"], [])
            req = json.loads(data)
            self.assertNotIn(tmp, req["model"]["prompt"])
            worker_ledger = Ledger(Path(tmp) / "isolated" / req["ledger"])
            self.assertEqual(statement.load(worker_ledger, trial.claim), statement.load(ledger, trial.claim))

    def test_only_structured_unfinished_goals_are_eligible(self):
        good = dict(outcome="failed", report=REPORT)
        self.assertTrue(pilot.unfinished(good))
        error = dict(GOAL, kind="tacticFailed")
        for change in ({"errors": []}, {"errors": [error]}, {"errors": [GOAL, error]},
                       {"errors": [dict(GOAL, message="unsolved goals")]},
                       {"errors": [dict(GOAL, message="x"*710 + "⊢ True")]},
                       {"errors": [dict(GOAL, message="x"*698 + "\n⊢ True")]},
                       {"goals": [{"goal": "⊢ True"}]}, {"environment_error": "timeout\n⊢ True"}):
            self.assertFalse(pilot.unfinished(dict(good, report=dict(REPORT, **change))))
        for outcome in ("clean", "reused", "environment-error"):
            self.assertFalse(pilot.unfinished(dict(good, outcome=outcome)))

    def test_only_validated_choices_enter_the_original_theorem(self):
        item = dict(name="toy", theorem="theorem toy : True := by", prop="True")
        content = floor.candidate(item, fixture.FINAL, "simp_all").decode()
        self.assertIn("  try intros\n  simp_all\n  all_goals omega\n", content)
        self.assertIn("theorem floor_statement_binding : (True) := @toy", content)
        self.assertNotIn("sorry", content)
        for prefix in ("simp_all\n  sorry", "witness", "", True):
            with self.assertRaises(ValueError):
                floor.candidate(item, fixture.FINAL, prefix)
        with self.assertRaises(ValueError):
            pilot.proof(dict(route="witness", values=[]), "omega")
        self.assertIn("import Mathlib.Analysis.Real.Sqrt", pilot.formal_imports("Real.sqrt x = 1"))
        self.assertIn("import Mathlib.Data.Int.ModEq", pilot.formal_imports("x ≡ y [ZMOD 7]"))

    def test_only_the_exact_terminal_placeholder_is_removed(self):
        src = floor.source
        header = "theorem toy : True := by"
        for suffix in ("\n  sorry", "\n  sorry\n  sorry", "\n  exact bad", "\nsorry"):
            item = {"formal_statement": header + suffix, "informal statement": "x",
                    "name": "toy", "header": src.HEADER}
            raw = json.dumps(item).encode()
            with patch.object(src, "SHA256", hashlib.sha256(raw).hexdigest()), \
                    patch.object(src, "draw", return_value=[item]):
                if suffix == "\n  sorry":
                    self.assertEqual(src.sample(raw)[0]["theorem"], header)
                else:
                    with self.assertRaises(ValueError):
                        src.sample(raw)

    def test_same_challenger_different_revision_and_authenticated_prefix(self):
        seen = set()
        with fixture.FormalPilotTests().workers() as (tmp, config, jobs, attempts):
            def run(path, *args):
                attempts.append(path.read_text())
                return REPORT if attempts[-1].endswith("  linarith\n") else dict(REPORT, errors=[])

            lean_try.try_file.side_effect = run
            for arm in ("restart", "continue"):
                folder = Path(tmp) / arm
                args = folder, fixture.CASE, fixture.TARGET, arm, 58, config
                row = pilot.trajectory(*args, pilot.WALL)
                prefix = "linarith" if arm == "continue" else None
                self.assertEqual((row["partial"], row["prefix"], row["draft"]), ("linarith", prefix, None))
                self.assertEqual((row["calls"], row["open_patches"]), (3, 1))
                self.assertTrue(row["candidate"])
                _, content = pilot_verify.verify_row(*args, row, seen)
                ending = "  linarith\n  all_goals omega\n" if prefix else "  try intros\n  omega\n"
                self.assertTrue(attempts[-1].endswith(ending))
                self.assertTrue(content.decode().endswith(ending))
                with self.assertRaisesRegex(ValueError, "row mismatch"):
                    pilot_verify.verify_row(*args, dict(row, prefix="aesop"), set())
                # Change only the interpretation during replay. All digests and
                # worker receipts still match, so the decision must be rechecked.
                with patch.object(pilot, "unfinished", return_value=False), \
                        self.assertRaisesRegex(ValueError, "incorrect partial feedback"):
                    pilot_verify.verify_row(*args, row, set())

                ledger = Ledger(folder / "ledger")
                report_hash = next(e["data"]["report_hash"] for e in ledger.read() if e["kind"] == "failed_route")
                fetch = Ledger.get_artifact

                def changed(ledger, digest):
                    data = fetch(ledger, digest)
                    if digest == report_hash:
                        return data.replace(b"Tactic.unsolvedGoals", b"tacticFailed")
                    return data

                with patch.object(Ledger, "get_artifact", changed), self.assertRaises(ValueError):
                    pilot_verify.verify_row(*args, row, set())
            self.assertEqual(len(seen), 6)
            self.assertEqual(jobs[:2], jobs[3:5])
            self.assertNotEqual(jobs[2], jobs[5])
            self.assertIn("remaining goals", jobs[5]["prompt"])

    def test_error_exit_after_good_stdout_cannot_supply_a_partial(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            lean_try.try_file.side_effect = lambda *a: REPORT
            folder = Path(tmp) / "restart"
            pilot.trajectory(folder, fixture.CASE, fixture.TARGET, "restart", 58, config, pilot.WALL)
            raw = json.loads((folder/"raw.json").read_bytes())
            trial = pilot.Trial(fixture.CASE, fixture.TARGET, "restart", 58, Ledger(folder/"ledger"), config)
            trial.outputs = raw["outputs"][:1]
            self.assertTrue(trial.outputs[0]["ok"])
            status = dict(raw["status"], steps=[dict(raw["status"]["steps"][0], outcome="error")])
            row = pilot.summarize(trial, status, True, 0, 1)
            self.assertIsNone(row["partial"])
            self.assertIsNone(row["draft"])

    def test_feedback_is_specific_to_the_worker_and_stage(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            folder = Path(tmp) / "continue"
            pilot.trajectory(folder, fixture.CASE, fixture.TARGET, "continue", 58, config, pilot.WALL)
            raw = json.loads((folder/"raw.json").read_bytes())
            ledger = Ledger(folder/"ledger")
            trial = pilot.Trial(fixture.CASE, fixture.TARGET, "continue", 58, ledger, config)
            trial.outputs = raw["outputs"]
            draft, review, revision = trial.outputs
            context = raw["status"]["steps"][0]["context_id"]
            failure = next(e for e in ledger.read() if e["kind"] == "failed_route")
            pilot_verify.verify_feedback(trial, [failure], draft, 0, context)
            for events, output, stage, actor in (
                    ([failure], draft, 0, "wrong worker"),
                    ([], dict(review, feedback={"detail": "worker id"}), 1, context),
                    ([], dict(review, source="unexpected"), 1, context),
                    ([failure], revision, 2, context),
                    ([], dict(revision, feedback={"outcome": "reused", "detail": ""}), 2, context)):
                with self.subTest(stage=stage), self.assertRaises(ValueError):
                    pilot_verify.verify_feedback(trial, events, output, stage, actor)

    def test_reused_failure_must_be_the_same_failed_draft(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _), \
                patch.object(fixture, "FINAL", fixture.DRAFT):
            args = Path(tmp) / "restart", fixture.CASE, fixture.TARGET, "restart", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            ledger = Ledger(args[0] / "ledger")
            trial = pilot.Trial(fixture.CASE, fixture.TARGET, "restart", 58, ledger, config)
            trial.outputs = json.loads((args[0] / "raw.json").read_bytes())["outputs"]
            last = trial.outputs[2]
            self.assertEqual(last["feedback"]["outcome"], "reused")
            self.assertIsNone(pilot_verify.verify_row(*args, row, set()))
            with self.assertRaisesRegex(ValueError, "wrong reused feedback"):
                pilot_verify.verify_feedback(trial, [], dict(last, source="other"), 2, "mock")

    def test_failed_continuation_binds_both_tactics(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, _, _):
            lean_try.try_file.side_effect = lambda *a: REPORT
            args = Path(tmp) / "continue", fixture.CASE, fixture.TARGET, "continue", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            self.assertEqual(row["prefix"], fixture.DRAFT["route"])
            self.assertIsNone(pilot_verify.verify_row(*args, row, set()))
            ledger = Ledger(args[0] / "ledger")
            trial = pilot.Trial(fixture.CASE, fixture.TARGET, "continue", 58, ledger, config)
            trial.outputs = json.loads((args[0] / "raw.json").read_bytes())["outputs"]
            first = next(e for e in ledger.read() if e["kind"] == "failed_route")
            with self.assertRaisesRegex(ValueError, "wrong failed draft or revision"):
                pilot_verify.verify_feedback(trial, [first], trial.outputs[2], 2, first["actor"]["context_id"])

    def test_failure_without_a_residual_restarts_in_both_arms(self):
        with fixture.FormalPilotTests().workers() as (tmp, config, jobs, attempts):
            for arm in ("restart", "continue"):
                args = Path(tmp) / arm, fixture.CASE, fixture.TARGET, arm, 58, config
                row = pilot.trajectory(*args, pilot.WALL)
                self.assertIsNone(row["partial"])
                self.assertIsNone(row["prefix"])
                self.assertTrue(pilot_verify.verify_row(*args, row, set()))
                self.assertTrue(attempts[-1].endswith("  try intros\n  omega\n"))
            self.assertEqual(jobs[:3], jobs[3:])

    def test_unfinished_draft_cannot_survive_a_stopped_review_as_a_proof(self):
        with fixture.FormalPilotTests().workers(failed_stage=1) as (tmp, config, _, _):
            lean_try.try_file.side_effect = lambda *a: REPORT
            args = Path(tmp) / "continue", fixture.CASE, fixture.TARGET, "continue", 58, config
            row = pilot.trajectory(*args, pilot.WALL)
            self.assertEqual(row["partial"], "linarith")
            self.assertFalse(row["candidate"] or row["draft"] or row["prefix"])
            self.assertIsNone(pilot_verify.verify_row(*args, row, set()))


class CampaignTests(test_proof_floor.Scratch):
    def test_unavailable_statement_halts_a_campaign(self):
        args = self.freeze()

        def missing(folder, *unused):
            folder.mkdir()
            return dict(ok=False, seconds=0.1, error="worker cannot find the frozen statement")

        with patch.object(pilot, "trajectory", side_effect=missing) as launch, \
                patch("builtins.print"), self.assertRaisesRegex(ValueError, "worker ledger unavailable"):
            floor.run(args)
        self.assertEqual(launch.call_count, 1)
        self.assertFalse((args.run / "complete.json").exists())
