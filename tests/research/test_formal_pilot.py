"""Exercise proof-only pilot scheduling and replay with synthetic workers and Lean feedback."""
from datetime import datetime, timedelta
from contextlib import contextmanager
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import _paths
sys.path.insert(0, str(_paths.ROOT / "scripts"))
import loop_pilot as pilot
import pilot_verify
from mathproof_core import agent_runner, failed_routes, lean_try, statement
from mathproof_core.ledger import Ledger

PREAMBLE = "open BigOperators Real Nat Topology Rat"
CASE = dict(id="toy", claim="theorem toy (n : ℕ) : n = n", proof_steps=[])
TARGET = "∀ n : ℕ, n = n"
DRAFT = dict(route="linarith", reason="draft")
REVIEW = dict(result="flaw", step=1, problem="unclosed goal", repair="try omega")
FINAL = dict(route="omega", reason="sorry\naxiom injected : False")


class FormalPilotTests(unittest.TestCase):
    def test_empty_steps_are_internal_only_and_legacy_negation_survives(self):
        targets = {CASE["id"]: TARGET}
        with self.assertRaises(ValueError):
            pilot.inputs([json.dumps(CASE)], targets)
        case, = pilot.inputs([json.dumps(dict(CASE, proof_steps=["first"]))], targets)
        self.assertIn("1. first", pilot.prompt(case, TARGET, "loop", 0, []))
        record = statement.build("pilot/toy", "pilot_target", TARGET)
        audit = dict(FINAL, verdict="INVALID", step=1, vacuous=False, polarity="negation",
                     route="witness", values=[0])
        decl, source = pilot_verify.source_for(record, audit, 1)
        self.assertEqual(decl, "pilot_target_negation")
        self.assertTrue(source.startswith(statement.solution_prefix(record, "negation")))
        self.assertIn(b"push Not", source)
        for answer, count in ((audit, 0), (FINAL, 1)):
            with self.assertRaises(ValueError):
                pilot_verify.source_for(record, answer, count)

    def test_only_menu_tactics_and_one_review_unit(self):
        record = statement.build("pilot/toy", "pilot_target", TARGET, PREAMBLE)
        for bad in (dict(route="omega\n  sorry"), dict(route="witness"), dict(values=[0]),
                    dict(polarity="negation"), dict(verdict="VALID"), dict(reason=" ")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pilot_verify.source_for(record, {**FINAL, **bad}, 0)
        spec = pilot.schema(0, True)
        for step in (1, None):
            pilot.validate(dict(REVIEW, step=step), spec)
        for step in (True, 0, 2):
            with self.subTest(step=step), self.assertRaises(ValueError):
                pilot.validate(dict(REVIEW, step=step), spec)

    def test_identical_environment_errors_stop_both_arms(self):
        actor = dict(context_id="mock", role="prover", kind="agent")
        claim = "pilot/toy"
        with tempfile.TemporaryDirectory() as tmp:
            for arm in ("baseline", "loop"):
                ledger = Ledger.init(Path(tmp) / arm)
                ledger.append("claim_created", claim, dict(kind="lemma", text=CASE["claim"]), actor)
                statement.record_statement(ledger, claim, "pilot_target", TARGET, PREAMBLE, actor=actor)
                error = dict(message="maximum heartbeats exceeded")
                report = dict(errors=[error], goals=[], warnings=[], environment_error=None)
                with (patch.object(pilot, "Path", lambda name: Path(tmp) / name),
                      patch.object(failed_routes, "_environment", return_value={}),
                      patch.object(lean_try, "try_file", return_value=report)):
                    result = pilot.record_answer(ledger, claim, actor, DRAFT, 0, arm, Path(tmp),
                                                 pilot.time.monotonic()+30)
                self.assertEqual(result["feedback"]["outcome"], "environment-error")

    @contextmanager
    def workers(self, *, bad_tactic="linarith", failed_stage=None):
        jobs, attempts = [], []

        def communicate(input, timeout):
            # Run the real worker in process, preserving its private directory and context.
            launch = popen.call_args.kwargs
            req = json.loads(input)
            reply = dict(ok=True, digest=config["digest"], answer=(DRAFT, REVIEW, FINAL)[req["stage"]])
            if req["stage"] == failed_stage:
                reply = dict(ok=False, error="model timeout")
            with (patch.object(sys, "stdin", io.StringIO(input.decode())),
                  patch.object(sys, "stdout", io.StringIO()) as out,
                  patch.object(sys, "path", sys.path.copy()),
                  patch.dict(os.environ, MATHPROOF_CONTEXT_ID=launch["env"]["MATHPROOF_CONTEXT_ID"]),
                  patch.object(pilot, "Path", lambda name: Path(launch["cwd"]) / name),
                  patch("subprocess.run") as model):
                model.return_value.returncode = 0
                model.return_value.stdout = json.dumps(reply)
                popen.return_value.returncode = pilot.worker()
                jobs.append(json.loads(model.call_args.kwargs["input"]))
            return out.getvalue().encode(), b""

        def feedback(path, project, timeout):
            attempts.append(path.read_text(encoding="utf-8"))
            errors = [dict(message="draft failed")] if attempts[-1].endswith(f"  {bad_tactic}\n") else []
            return dict(errors=errors, warnings=[], goals=[], environment_error=None)

        with (tempfile.TemporaryDirectory() as tmp, patch.dict(agent_runner.ADAPTERS),
              patch("subprocess.Popen") as popen,
              patch.object(failed_routes, "_environment", return_value={"lake-manifest.json": None}),
              patch.object(lean_try, "try_file", side_effect=feedback)):
            popen.return_value.communicate.side_effect = communicate
            config = dict(model="mock", digest="a" * 64, project=tmp, scripts=str(_paths.SCRIPTS),
                          preamble=PREAMBLE)
            yield tmp, config, jobs, attempts

    def test_clean_draft_can_survive_a_failed_revision_or_worker(self):
        for stage in (None, 1, 2):
            with self.subTest(stage=stage), self.workers(bad_tactic="omega", failed_stage=stage) as fixture:
                tmp, config, _, _ = fixture
                folder = Path(tmp) / "loop"
                args = folder, CASE, TARGET, "loop", 17
                row = pilot.trajectory(*args, config, pilot.WALL)
                self.assertEqual(row["ok"], stage is None)
                self.assertEqual(row["draft"], DRAFT)
                self.assertFalse(row["candidate"])
                self.assertIsNone(pilot_verify.verify_row(*args, config, row, set()))
                with self.assertRaisesRegex(ValueError, "row mismatch"):
                    pilot_verify.verify_row(*args, config, dict(row, draft=FINAL), set())
                if stage is None:
                    continue
                # A stopped trajectory must still validate the nominated source.
                raw = json.loads((folder / "raw.json").read_bytes())
                draft_sha = raw["outputs"][0]["source"]
                fetch = Ledger.get_artifact

                def corrupted(ledger, sha):
                    return b"bogus" if sha == draft_sha else fetch(ledger, sha)

                with (patch.object(Ledger, "get_artifact", corrupted),
                      self.assertRaisesRegex(ValueError, "different proof source")):
                    pilot_verify.verify_row(*args, config, row, set())

    def test_stopped_trial_needs_a_terminal_record_and_survives_missing_usage(self):
        with self.workers(failed_stage=1, bad_tactic="omega") as (tmp, config, _, _):
            folder = Path(tmp) / "loop"
            pilot.trajectory(folder, CASE, TARGET, "loop", 17, config, pilot.WALL)
            ledger = Ledger(folder / "ledger")
            raw = json.loads((folder / "raw.json").read_bytes())
            events = ledger.read()
            stop = events[-1]
            data = stop["data"]
            bad_count = dict(data, budget=dict(data["budget"], attempts_used=1))
            for invalid in (events[:-1], events + [stop], events + [events[0]],
                            events[:-1] + [dict(stop, claim="other")],
                            events[:-1] + [dict(stop, data=dict(data, reason="unrelated"))],
                            events[:-1] + [dict(stop, data=bad_count)]):
                trial = pilot.Trial(CASE, TARGET, "loop", 17, ledger, config)
                with self.assertRaisesRegex(ValueError, "trial stop"):
                    pilot_verify.receipt_data(trial, raw, invalid, set())
            trial = pilot.Trial(CASE, TARGET, "loop", 17, ledger, config)
            pilot_verify.receipt_data(trial, raw, events, set())
            trial.outputs[0].update(prompt_tokens=5, output_tokens=7)
            for invalid in ("unavailable", -1, True):
                trial.outputs[-1].update(prompt_tokens=invalid, output_tokens=invalid)
                row = pilot.summarize(trial, raw["status"], True, 0, 1)
                self.assertEqual(row["draft"], DRAFT)
                self.assertTrue(row["partial_tokens"])
                self.assertEqual((row["prompt_tokens"], row["output_tokens"]), (5, 7))

    def test_clean_draft_is_ineligible_after_a_clock_gap(self):
        with self.workers(bad_tactic="omega") as (tmp, config, _, _):
            folder = Path(tmp) / "loop"
            row = pilot.trajectory(folder, CASE, TARGET, "loop", 17, config, pilot.WALL)
            self.assertEqual(row["draft"], DRAFT)
            trial = pilot.Trial(CASE, TARGET, "loop", 17, Ledger(folder / "ledger"), config)
            raw = json.loads((folder / "raw.json").read_bytes())
            trial.outputs = raw["outputs"]
            late = pilot.summarize(trial, raw["status"], True, 0, pilot.WALL + 1)
            self.assertFalse(late["within_budget"])
            self.assertIsNone(late["draft"])

    def test_paired_workers_freeze_and_replay_the_same_target(self):
        seen = set()
        with self.workers() as (tmp, config, jobs, attempts):
            for case, seed, arm in pilot.design([CASE], [17]):
                folder = Path(tmp) / arm
                args = folder, case, TARGET, arm, seed
                row = pilot.trajectory(*args, config, pilot.WALL)
                self.assertTrue(row["ok"] and row["candidate"] and row["changed"], row)
                self.assertIsNone(row["draft"])
                self.assertEqual((row["calls"], row["open_patches"]), (3, int(arm == "loop")))
                budget = next(e["data"] for e in Ledger(folder / "ledger").read() if e["kind"] == "budget")
                self.assertEqual((budget["attempts"], budget["wall_seconds"]), (3, pilot.WALL))
                decl, source = pilot_verify.verify_row(*args, config, row, seen)
                self.assertEqual(decl, "pilot_target")
                header = f"{PREAMBLE}\n\ntheorem pilot_target : ({TARGET}) := by\n  try intros\n"
                self.assertEqual(source, ("import Mathlib\n\n" + header + "  omega\n").encode())
                self.assertEqual(attempts[-2:], [pilot.FORMAL_IMPORTS + header + f"  {tactic}\n"
                                                for tactic in ("linarith", "omega")])
                with self.assertRaisesRegex(ValueError, "target mismatch"):
                    pilot_verify.verify_row(*args, dict(config, preamble=""), row, set())
                raw = json.loads((folder / "raw.json").read_bytes())
                with self.assertRaisesRegex(ValueError, "generation settings"):
                    pilot_verify.verify_row(folder, case, TARGET, arm, seed+1,
                                            config, dict(row, seed=seed+1), set())
                self.assertTrue(row["within_budget"])
                self.assertGreaterEqual(row["ledger_seconds"], 0)
                with (patch.object(pilot, "WALL", pilot.WALL + 1),
                      self.assertRaisesRegex(ValueError, "formal budget")):
                    pilot_verify.verify_row(*args, config, row, set())
                with self.assertRaisesRegex(ValueError, "row mismatch"):
                    pilot_verify.verify_row(*args, config, dict(row, seconds=481), set())
                ledger = Ledger(folder / "ledger")
                events = ledger.read()
                trial = pilot.Trial(case, TARGET, arm, seed, ledger, config)
                trial.outputs = raw["outputs"]
                for delta in (-1, 481):
                    start = datetime.fromisoformat(events[0]["ts"].replace("Z", "+00:00"))
                    late = dict(events[-1], ts=(start + timedelta(seconds=delta)).isoformat())
                    with patch.object(ledger, "read", return_value=events[:-1] + [late]):
                        counted = pilot.summarize(trial, raw["status"], True, 0, row["seconds"])
                    self.assertEqual(counted["ledger_seconds"], delta)
                    self.assertFalse(counted["within_budget"] or counted["candidate"])
                latest = next(e for e in reversed(events) if e["kind"] == "informal_proof")
                latest["data"]["feedback"]["outcome"] = "failed"
                trial = pilot.Trial(case, TARGET, arm, seed, ledger, config)
                with self.assertRaisesRegex(ValueError, "feedback mismatch"):
                    pilot_verify.receipt_data(trial, raw, events, set())
                raw["outputs"][0]["answer"]["route"] = "ring"
                pilot.save(folder / "raw.json", raw)
                with self.assertRaisesRegex(ValueError, "transcript mismatch"):
                    pilot_verify.verify_row(*args, config, row, set())

        self.assertEqual(len(attempts), 4)
        self.assertEqual(len(seen), 6)
        self.assertEqual([j["seed"] for j in jobs], [17, 18, 19] * 2)
        for i, job in enumerate(jobs):
            self.assertEqual({k: job[k] for k in pilot.CONFIG}, pilot.CONFIG)
            self.assertEqual(job["schema"], pilot.schema(0, i % 3 == 1))
            self.assertIn(CASE["claim"], job["prompt"])
            self.assertNotIn(TARGET, job["prompt"])
            self.assertEqual("draft failed" in job["prompt"], i % 3 != 0)
        self.assertEqual(jobs[0], jobs[3])
        self.assertNotEqual(jobs[1]["prompt"], jobs[4]["prompt"])
