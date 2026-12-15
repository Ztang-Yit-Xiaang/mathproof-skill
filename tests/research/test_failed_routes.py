"""A failed tactic is feedback for future attempts, never a check of a claim."""

import json
import os
from pathlib import Path
from unittest.mock import patch

import _paths
from mathproof_core import budget, failed_routes as routes, replay, statement
from mathproof_core.events import is_status_bearing
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status
from test_scheduler_stub import CLAIM, CLI, FakeRunner, LoopCase, Policy, prove

SOURCE = "example (p : Prop) : p := by\n  exact True.intro\n"
OTHER = "inv/other"


def feedback(line=2, message="type mismatch\np : Prop\n⊢ p", *, goal=None, error=None):
    pos = {"line": line, "column": 2, "file": "Proof.lean"}
    return {"backend": "file", "file": "Proof.lean", "seconds": 0.01, "environment_error": error,
            "errors": [] if goal or error or not message else [
                {**pos, "end_line": line, "end_column": 18, "message": message, "severity": "error", "kind": "tactic"}],
            "warnings": [], "goals": [{**pos, "goal": goal}] if goal else []}


class RouteCase(LoopCase):
    def setUp(self):
        super().setUp()
        self.project = self.root / "project"
        self.project.mkdir()
        (self.project / "lakefile.toml").write_text('name = "demo"\n')
        self.source = self.root / "A.lean"
        self.source.write_text(SOURCE)
        probe = patch.object(routes.lean_try, "try_file", return_value=feedback())
        self.probe = probe.start()
        self.addCleanup(probe.stop)

    def attempt(self, claim=CLAIM, **opts):
        opts.setdefault("max_probes", 0)
        return routes.try_route(self.ledger, claim, self.source, self.project, **opts)


class MemoryTests(RouteCase):
    def test_unchanged_attempt_reuses_stored_failure_across_reopens_and_paths(self):
        before = derive_status(self.ledger.read(), CLAIM, {})
        original = self.attempt()
        self.assertEqual(original["outcome"], "failed")
        self.ledger = Ledger(self.ledger.directory)
        self.source = self.source.rename(self.root / "B.lean")
        again = self.attempt()
        self.assertEqual(again["outcome"], "reused")
        self.assertEqual(again["seq"], original["seq"])
        self.assertEqual(again["report"]["errors"][0]["message"], feedback()["errors"][0]["message"])
        self.assertEqual(self.probe.call_count, 1)
        created, route = self.ledger.read()
        self.assertEqual(route["kind"], "failed_route")
        self.assertFalse(is_status_bearing(route["kind"]))
        self.assertEqual(route["data"]["target"], created["hash"])
        self.assertEqual(route["data"]["artifact"], Ledger.artifact_hash(SOURCE.encode()))
        self.assertEqual(routes.show_route(self.ledger, CLAIM, route["seq"])["source"], SOURCE)
        self.assertEqual(derive_status(self.ledger.read(), CLAIM, {}), before)
        self.assertTrue(replay.verify_investigation(self.ledger.directory)["ok"])

    def test_claim_polarity_freeze_and_changed_context_each_get_a_new_attempt(self):
        self.ledger.append("claim_created", OTHER, {"text": "Other", "kind": "lemma"}, CLI)
        trials = [self.attempt(), self.attempt(OTHER), self.attempt(polarity="negation")]
        statement.record_statement(self.ledger, CLAIM, "new_claim", "True")
        trials.append(self.attempt())
        self.source.write_text(SOURCE.replace("(p : Prop)", "(p : Prop) (hp : p)"))
        trials.append(self.attempt())
        self.source.write_text(SOURCE.replace("exact True.intro", "assumption"))
        trials.append(self.attempt())
        self.assertEqual(self.probe.call_count, len(trials))
        self.assertEqual(len({r["route"]["fingerprint"] for r in trials}), len(trials))
        self.assertEqual(len(routes.list_routes(self.ledger, CLAIM, polarity="claim")), 4)
        with self.assertRaises(ValueError):
            routes.show_route(self.ledger, OTHER, trials[0]["seq"])

    def test_environment_and_local_dependency_changes_allow_retries(self):
        self.source.write_text("import Local\n" + SOURCE)
        (self.project / "Local.lean").write_text("import Helper\n")
        self.attempt()
        for filename in ("lean-toolchain", "lake-manifest.json", "Helper.lean", "Local.lean", "lakefile.toml"):
            with self.subTest(filename):
                (self.project / filename).write_text("changed")
                self.assertEqual(self.attempt()["outcome"], "failed")
                self.assertEqual(self.attempt()["outcome"], "reused")

    def test_read_errors_timeouts_missing_imports_and_clean_runs_are_not_learned(self):
        for response in (feedback(error="timed out"), feedback(message="unknown module prefix 'Absent'"),
                         feedback(message=None)):
            self.probe.return_value = response
            outcome = "clean" if not response["errors"] and not response["environment_error"] else "environment-error"
            for _ in range(2):
                self.assertEqual(self.attempt()["outcome"], outcome)
        self.assertEqual(self.probe.call_count, 6)
        self.assertEqual(routes.list_routes(self.ledger, CLAIM), [])
        self.assertEqual(len(self.ledger.read()), 1)

    def test_goals_alone_count_and_are_kept_in_the_fingerprint(self):
        self.source.write_text("example (p : Prop) : p := by\n  sorry\n")
        self.probe.return_value = feedback(goal="p : Prop\n⊢ p")
        item = self.attempt()["route"]
        self.assertIn("⊢ p", item["cause"])
        self.assertEqual(self.attempt()["outcome"], "reused")
        self.assertEqual(self.probe.call_count, 1)

    def test_error_and_open_goals_each_distinguish_fingerprints(self):
        def run(message, goal):
            other = Ledger.init(self.root / (message + goal))
            other.append("claim_created", CLAIM, {"text": "1 + 1 = 2.", "kind": "theorem"}, CLI)
            statement.record_statement(other, CLAIM, "t", "True")
            self.probe.return_value = dict(feedback(message=message), goals=feedback(goal=goal)["goals"])
            return routes.try_route(other, CLAIM, self.source, self.project, max_probes=0)["route"]["fingerprint"]
        self.assertEqual(len({run("err", "p"), run("err", "q"), run("bad", "p")}), 3)

    def test_source_diagnostic_pair_cannot_be_substituted(self):
        self.attempt()
        data = self.ledger.read()[-1]["data"]
        altered = dict(data, fragment=self.ledger.put_artifact(b"example : True := trivial"))
        self.ledger.append("failed_route", CLAIM, altered, CLI)
        self.assertTrue(self.ledger.verify().ok)
        self.assertFalse(replay.verify_investigation(self.ledger.directory)["ok"])
        with self.assertRaises(ValueError):
            self.attempt()

    def test_changed_project_during_feedback_does_not_poison_cache(self):
        def change(*args):
            (self.project / "lean-toolchain").write_text("other")
            return feedback()
        self.probe.side_effect = change
        self.assertEqual(self.attempt()["outcome"], "environment-error")
        self.assertFalse(routes.list_routes(self.ledger, CLAIM))

    def test_deadline_and_probe_limit_are_enforced(self):
        for args in ({"max_probes": -1}, {"timeout": 0}, {"timeout": float("nan")}):
            with self.assertRaises(ValueError):
                self.attempt(**args)
        self.budget(3, wall_seconds=20)
        self.attempt(timeout=60)
        self.assertLessEqual(self.probe.call_args.args[2], 20)

    def test_missing_file_is_environment_error(self):
        self.source.unlink()
        self.assertEqual(self.attempt()["outcome"], "environment-error")
        self.probe.assert_not_called()

    def test_tampered_artifact_cannot_suppress_work(self):
        first = self.attempt()
        for key in ("artifact", "report_hash"):
            with self.subTest(key):
                stored = self.ledger.read()[-1]["data"][key]
                path = self.ledger.artifacts_dir / stored
                held = path.rename(self.root / "held")
                try:
                    self.assertFalse(replay.verify_investigation(self.ledger.directory)["ok"])
                    with self.assertRaises(ValueError):
                        self.attempt()
                    with self.assertRaises(ValueError):
                        routes.show_route(self.ledger, CLAIM, first["seq"])
                finally:
                    held.rename(path)

    def test_unknown_claim_and_exhausted_budget_do_not_start_lean(self):
        with self.assertRaises(ValueError):
            self.attempt("inv/unknown")
        self.budget(1, wall_seconds=0)
        with self.assertRaises(budget.BudgetExhausted):
            self.attempt()
        self.probe.assert_not_called()

    def test_feedback_never_makes_a_check_or_improves_the_budget(self):
        self.budget(2, stop_after_no_progress=1)
        FakeRunner({"prover": lambda ledger, ctx: self.attempt()})(self.ledger, "try", "prover", claim=CLAIM)
        self.assertEqual(budget.state(self.ledger)["exhausted"], "no_progress")
        self.assertNotIn("check", self.kinds_after(0))


class ReductionTests(RouteCase):
    def test_changed_file_reducing_to_a_known_failure_reuses_its_diagnostic(self):
        first = self.attempt()["route"]
        self.source.write_text("-- extra context\n" + SOURCE)
        self.probe.side_effect = [feedback(3), feedback(3, goal="p : Prop\n⊢ p")]
        revised = self.attempt(max_probes=2)["route"]
        self.assertNotEqual(first["artifact"], revised["artifact"])
        self.assertEqual(first["artifact"], revised["fragment"])
        self.assertEqual(self.probe.call_count, 3)

    def test_disposable_hole_yields_checked_example_or_falls_back(self):
        tactic = "  exact True.intro"
        full = "example (p q : Prop) : p := by\n" + tactic + "\n"
        self.source.write_text(full)
        self.probe.side_effect = [feedback(message="type mismatch\np q : Prop\n⊢ p"),
                                  feedback(goal="p q : Prop\n⊢ p"), feedback()]
        item = self.attempt(max_probes=2)["route"]
        self.assertEqual((item["probes"], item["reduction"]), (2, "goal-example"))
        self.assertEqual(routes.show_route(self.ledger, CLAIM, item["seq"])["source"], SOURCE)
        self.assertEqual(self.source.read_text(), full)
        self.source.write_text(SOURCE)
        replayed = self.attempt()
        self.assertEqual(replayed["outcome"], "reused")
        self.assertEqual(replayed["report"]["errors"], [dict(feedback()["errors"][0], file=str(self.source))])
        self.assertEqual(self.probe.call_count, 3)
        for path in self.ledger.artifacts_dir.iterdir():
            self.assertNotIn(b"sorry", path.read_bytes())

    def test_reject_different_error_or_error_location_or_clean_variant(self):
        for i, decoy in enumerate((feedback(message="type mismatch\n⊢ q"), feedback(line=1),
                                   feedback(message=None), feedback(goal="⊢ p"))):
            self.source.write_text(f"-- {i}\n" + SOURCE)
            self.probe.side_effect = [feedback(3), feedback(3, goal="p : Prop\n⊢ p"), decoy]
            route = self.attempt(max_probes=2)["route"]
            self.assertEqual((route["probes"], route["reduction"]), (2, "original"))
            self.assertEqual(route["fragment"], route["artifact"])

    def test_bad_reduction_probe_stops_and_does_not_replace_original_error(self):
        self.source.write_text("-- noise\n" + SOURCE)
        self.probe.side_effect = [feedback(3), feedback(error="timed out")]
        route = self.attempt(max_probes=8)["route"]
        self.assertEqual(route["probes"], 1)
        self.assertEqual(route["fragment"], route["artifact"])
        self.assertEqual(self.attempt()["outcome"], "reused")

    def test_line_reductions_retain_every_reproduced_pair_and_keep_the_goal(self):
        minimal = "import Init\nexample : False := by\n  sorry\n"
        original = minimal.replace("example", "-- noise\n\nexample") + "\n-- after\n"
        self.source.write_text(original)
        def backend(file, project, timeout):
            lines = Path(file).read_text().splitlines()
            self.assertIn("import Init", lines)
            self.assertIn("example : False := by", lines)
            return feedback(lines.index("  sorry") + 1, goal="⊢ False")
        self.probe.side_effect = backend
        item = self.attempt(max_probes=8)["route"]
        self.assertEqual(item["reduction"], "line-deletion")
        self.assertEqual(routes.show_route(self.ledger, CLAIM, item["seq"])["source"], minimal)
        steps = self.ledger.read()[-1]["data"]["reductions"]
        self.assertGreaterEqual(len(steps), 2)
        for s in steps:
            stored = json.loads(self.ledger.get_artifact(s["fragment_report"]))
            self.assertEqual(stored["source_hash"], s["fragment"])
        (self.ledger.artifacts_dir / steps[0]["fragment_report"]).unlink()
        self.assertFalse(replay.verify_investigation(self.ledger.directory)["ok"])

    def test_line_reduction_rejects_changed_diagnostic_goal_or_position(self):
        for i, wrong in enumerate((feedback(message="different"), feedback(3),
                                   dict(feedback(), goals=feedback(goal="⊢ q")["goals"]))):
            self.source.write_text(f"-- noise {i}\n" + SOURCE)
            self.probe.side_effect = [feedback(3), feedback(3), wrong]
            item = self.attempt(max_probes=2)["route"]
            self.assertEqual(item["reduction"], "original")


class LoopTests(RouteCase):
    def test_prover_gets_prior_failure_and_stop_hands_off_fragment(self):
        self.budget(1)
        item = self.attempt()["route"]
        result = self.run_loop(project=self.project)
        prompt = self.runner.calls[0]["prompt"]
        self.assertIn("route try", prompt)
        self.assertIn(item["fragment"], prompt)
        self.assertIn("type mismatch", prompt)
        self.assertIn(item["fragment"], " ".join(result["open_items"]))
        self.assertEqual(result["failed_routes"][0]["seq"], item["seq"])
        self.assertEqual(result["verdict"], "UNVERIFIED")

    def test_declared_unchanged_retry_does_not_launch_a_worker(self):
        self.budget(2)
        item = self.attempt()["route"]
        action = dict(prove(), route={"artifact": item["artifact"], "polarity": "claim"})
        policy = Policy([action])
        result = self.run_loop(policy, project=self.project)
        self.assertEqual(result["outcome"], "stopped")
        self.assertIn("unchanged", result["reason"])
        self.assertEqual(self.runner.calls, [])
        self.assertEqual(policy.views[0]["failed_routes"][0]["fingerprint"], item["fingerprint"])
        self.assertEqual(budget.state(self.ledger)["attempts_used"], 0)

    def test_new_environment_or_changed_artifact_can_launch(self):
        self.budget(2)
        item = self.attempt()["route"]
        (self.project / "lean-toolchain").write_text("different")
        other = self.ledger.put_artifact(b"example : True := trivial")
        changed = Policy([dict(prove(), route={"artifact": h, "polarity": "claim"})
                          for h in (item["artifact"], other)])
        self.run_loop(changed, project=self.project)
        self.assertEqual(len(self.runner.calls), 2)

    def test_completed_but_blocked_worker_hands_off_to_another_prover(self):
        self.budget(2)
        def stuck(ledger, context):
            with patch.dict(os.environ, MATHPROOF_CONTEXT_ID=context):
                self.attempt()
        runner = FakeRunner({"prover": stuck})
        self.run_loop(runner=runner, project=self.project)
        self.assertEqual(runner.roles(), ["prover", "prover"])
        self.assertIn("route show", runner.calls[1]["prompt"])
        self.assertEqual(self.probe.call_count, 1)

    def test_prefreeze_history_is_available_but_not_an_active_obstacle(self):
        self.budget(2)
        route = self.attempt()["route"]
        statement.record_statement(self.ledger, CLAIM, "target", "True")
        result = self.run_loop(Policy([]))
        self.assertNotIn("failed_routes", result)
        self.assertNotIn(route["fragment"], " ".join(result["open_items"]))
        self.assertEqual(routes.list_routes(self.ledger, CLAIM), [route])
