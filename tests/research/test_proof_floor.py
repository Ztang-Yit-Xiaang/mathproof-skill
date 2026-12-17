"""Synthetic proof-floor invariants. No access to the external corpus or model."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import _paths

sys.path.insert(0, str(_paths.ROOT / "scripts"))
import proof_floor as floor

ITEM = dict(name="synthetic", theorem="theorem synthetic (n : ℕ) : n + 0 = n := by",
            prop="∀ (n : ℕ), n + 0 = n", informal="withheld text", stratum="other")
ANSWER = dict(route="ring", reason="IGNORE\naxiom forged : False")


class Scratch(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def freeze(self):
        args = SimpleNamespace(project=self.root, plan=self.root / "plan.json",
                               data=self.root / "inputs", run=self.root / "attempts")
        args.data.write_bytes(b"synthetic")
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (self.root / name).write_text("fixed")
        replacement = patch.object(floor.source, "sample", return_value=[ITEM])
        replacement.start()
        self.addCleanup(replacement.stop)
        meta = floor.design(args.data.read_bytes(), args.project)[0]
        floor.write_new(args.plan, meta)
        args.pin = floor.pilot.digest(args.plan.read_bytes())
        return args


class PinTests(Scratch):
    def test_plan_records_direction_budgets_and_source(self):
        args = self.freeze()
        plan, config, jobs, items = floor.pinned(args, args.pin)
        self.assertEqual(plan["order"], [["synthetic", 58, "baseline"], ["synthetic", 58, "loop"]])
        self.assertEqual(plan["margin_net_targets"], 2)
        self.assertEqual(plan["max_calls"], 3)
        self.assertEqual(plan["wall_seconds"], 480)
        self.assertEqual(plan["options"]["limit"], 224)
        self.assertEqual(plan["worker_seconds"], 225)
        self.assertEqual(plan["lean_seconds"], 90)
        self.assertEqual(plan["campaign_seconds"], 12000)
        self.assertEqual(plan["tactics"], list(floor.pilot.TACTICS))
        self.assertEqual(config["preamble"], floor.source.OPEN)
        self.assertEqual(items["synthetic"], ITEM)
        self.assertNotIn(ITEM["informal"], str(jobs))
        for script in ("pilot_model.py", "loop_pilot.py", "pilot_verify.py",
                       "proof_floor.py", "minif2f_sample.py", "runtime"):
            self.assertIn(script, plan["sha256"])

    def test_changed_project_or_wrong_plan_pin(self):
        args = self.freeze()
        with self.assertRaisesRegex(ValueError, "digest"):
            floor.pinned(args, "0"*64)
        (self.root / "lean-toolchain").write_text("changed")
        with self.assertRaisesRegex(ValueError, "runtime"):
            floor.pinned(args, args.pin)

    def test_freeze_cannot_overwrite_prior_record(self):
        args = self.freeze()
        with self.assertRaises(FileExistsError):
            floor.write_new(args.plan, {})

    def test_completeness_and_changed_receipt_before_replay(self):
        args = self.freeze()
        args.run.mkdir()
        path = args.run / "complete.json"
        floor.write_new(path, {"plan": args.pin, "seconds": 0.2, "rows": []})
        args.receipt = "0"*64
        with self.assertRaisesRegex(ValueError, "completion"):
            floor.replay(args)
        args.receipt = floor.pilot.digest(path.read_bytes())
        with self.assertRaisesRegex(ValueError, "incomplete"):
            floor.replay(args)

    def test_no_shortened_trial_at_the_deadline(self):
        args = self.freeze()
        clock = [0.]
        def first(*items):
            clock[0] = floor.CAP-2
            items[0].mkdir()
            return dict(ok=True, seconds=0.1)
        with (patch.object(floor.time, "monotonic", side_effect=lambda: clock[0]),
              patch.object(floor.pilot, "trajectory", side_effect=first) as run,
              contextlib.redirect_stdout(io.StringIO()),
              self.assertRaisesRegex(ValueError, "full trial")):
            floor.run(args)
        self.assertEqual(run.call_count, 1)
        self.assertEqual(run.call_args.args[-1], floor.pilot.WALL)
        self.assertFalse((args.run/"complete.json").exists())

    def test_only_verified_candidates_enter_gate(self):
        args = self.freeze()
        args.run.mkdir()
        row = dict(answer=ANSWER, seconds=.1, ok=True, replayed=True, calls=3, candidate=True)
        for arm in ("baseline", "loop"):
            folder = args.run / f"synthetic-58-{arm}"
            folder.mkdir()
            floor.write_new(folder / "row.json", row)
        path = args.run / "complete.json"
        def stage(seconds):
            path.write_text(json.dumps(dict(plan=args.pin, rows=[row,row], seconds=seconds)))
            args.receipt = floor.pilot.digest(path.read_bytes())
        stage(1)
        with patch.object(floor, "verify_row", side_effect=[None, ("pilot_target", b"dummy")]) as verify:
            _, proofs, attempts = floor.replay(args)
        self.assertEqual(verify.call_count, 2)
        self.assertEqual(len(proofs), 1)
        self.assertIsNone(attempts[0]["candidate"])
        self.assertEqual(proofs[attempts[1]["candidate"]], ("synthetic", floor.candidate(ITEM, ANSWER)))
        stage(.1)
        with patch.object(floor, "verify_row", return_value=None), self.assertRaisesRegex(ValueError, "inconsistent"):
            floor.replay(args)
        stage(1)
        (folder / "row.json").write_text("{}")
        with patch.object(floor, "verify_row", return_value=None), self.assertRaisesRegex(ValueError, "row changed"):
            floor.replay(args)


class BindingTests(Scratch):
    def test_original_header_preserved_and_only_route_is_used(self):
        src = floor.candidate(ITEM, ANSWER).decode()
        self.assertTrue(src.startswith(floor.source.PREFIX + ITEM["theorem"] + "\n"))
        self.assertIn("  ring\n", src)
        self.assertIn("theorem floor_statement_binding : (∀ (n : ℕ), n + 0 = n) := @synthetic", src)
        self.assertNotIn("forged", src)
        self.assertNotIn("maxHeartbeats 0", src)
        for route in ("witness", "ring\n  sorry", "native_decide"):
            with self.subTest(route=route), self.assertRaises(ValueError):
                floor.candidate(ITEM, dict(ANSWER, route=route))
        with self.assertRaisesRegex(ValueError, "type changed"):
            floor.candidate(dict(ITEM, prop="True"), ANSWER)

    def test_both_declarations_and_project_pin_are_required(self):
        src = floor.candidate(ITEM, ANSWER)
        sha = floor.pilot.digest(src)
        proofs = {sha: ("synthetic", src)}
        for index, (pinned, target, binding, passed) in enumerate([
                (True, True, True, True), (False, True, True, False),
                (True, False, True, False), (True, True, False, False)]):
            names = ["synthetic"]*target + [floor.BRIDGE]*binding
            report = dict(pinned=pinned, status="PASS", problems=[],
                          declarations=[dict(kind="theorem", name=n, axioms=[]) for n in names])
            with patch.object(floor.gate, "run_checker", return_value=report) as call, \
                    contextlib.redirect_stdout(io.StringIO()):
                results = floor.check(proofs, self.root / str(index), self.root)
            call.assert_called_once_with(src, "synthetic", self.root)
            self.assertIs(results[sha]["passed"], passed)


class MarginTests(unittest.TestCase):
    def test_use_net_paired_gain_and_count_each_shared_proof_once_per_arm(self):
        rows, reports = [], {}
        for i, (left, right) in enumerate([(True,True), (True,False), (False,True),
                                            (None,True), (None,None), (None,True)]):
            for arm, outcome in (("baseline",left), ("loop",right)):
                key = None if outcome is None else f"{i}-{outcome}"
                rows.append(dict(id=str(i), arm=arm, candidate=key))
                if key:
                    reports[key] = dict(name=str(i), passed=outcome)
        whole = floor.score(rows, reports)
        self.assertEqual(whole["successes"], dict(baseline=2, loop=4))
        self.assertEqual([whole[k] for k in ("wins", "losses", "ties")], [3,1,2])
        self.assertTrue(whole["margin_met"])
        del reports["5-True"]
        self.assertFalse(floor.score(rows[:-2], reports)["margin_met"])

    def test_unpaired_duplicate_or_misattributed_gate_is_an_error(self):
        a = dict(arm="loop", id="x", candidate="s")
        b = dict(arm="baseline", id="x", candidate=None)
        valid = {"s": dict(name="x", passed=True)}
        collision = [dict(a, id="y"), dict(b, id="y"), a, b]
        for rows, checks in ((collision,valid), ([a],valid), ([a,a,b],valid), ([a,b],{}),
                             ([a,b],{"s": dict(name="y",passed=True)}),
                             ([a,b],{"s": dict(name="x",passed=1)}),
                             ([a,b],dict(valid, extra=valid["s"]))):
            with self.assertRaises(ValueError):
                floor.score(rows, checks)
