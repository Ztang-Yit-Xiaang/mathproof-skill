"""Loop handoff is an operational stop with inspectable evidence, never a verdict."""

import json
from types import SimpleNamespace
from unittest.mock import patch

import _paths
from mathproof_core import budget, replay, scheduler, statement
from mathproof_core.status import derive_status
from test_scheduler_stub import CLAIM, CLI, FakeRunner, LoopCase, Policy, agent, audit_latest, write_proof


class LoopBoundaryTests(LoopCase):
    def test_scoped_stop_and_reread(self):
        self.ledger.append("claim_created", "inv/other", {"text": "Other.", "kind": "lemma"}, CLI)
        self.budget(2)
        result = self.run_loop(Policy([]))
        events = self.ledger.read()
        self.assertEqual([e["claim"] for e in events if e["kind"] == "budget_stop"], [CLAIM])
        self.assertEqual(result["headline"], "unresolved")
        self.assertEqual(result["headline"], derive_status(events, CLAIM, {})["headline"])
        self.assertEqual(derive_status(events, "inv/other", {})["headline"], "conjecture")
        self.assertIn("inv/other", budget.stop(self.ledger, "explicit global stop")["claims"])

    def test_wall_time_caps_each_launch_and_charges_the_policy(self):
        self.budget(3, wall_seconds=10)
        clock = SimpleNamespace(now=10)
        class Delayed(Policy):
            def next_step(self, view):
                clock.now = (12, 18, 21)[len(self.views)]
                return super().next_step(view)

        from test_scheduler_stub import prove
        with patch.object(scheduler, "time", SimpleNamespace(monotonic=lambda: clock.now)):
            result = self.run_loop(policy=Delayed([prove()] * 3))
            launched = self.runner.calls
            self.assertFalse(self.run_loop()["steps"])
        self.assertEqual(budget.state(self.ledger)["exhausted"], "wall_seconds")
        self.assertFalse(self.ledger.read()[-1]["data"]["early"])
        self.assertEqual(len(result["steps"]), 2)
        self.assertEqual(result["reason"], "budget exhausted: wall_seconds")
        first, second = launched
        self.assertTrue(0 < first["timeout"] <= 8)
        self.assertTrue(0 < second["timeout"] <= 2)

    def test_latest_wall_budget_is_enforced(self):
        self.budget(3, wall_seconds=500)
        fake = FakeRunner()
        def shrink(*args, **kwargs):
            fake(*args, **kwargs)
            self.budget(3, wall_seconds=5)
        self.run_loop(runner=shrink)
        self.assertLessEqual(fake.calls[1]["timeout"], 5)

    def test_malformed_run_is_refused(self):
        self.budget(3)
        self.ledger.append("agent_run", CLAIM, {}, CLI)
        with self.assertRaises(scheduler.SchedulerError):
            self.run_loop()
        self.assertFalse(replay.verify_investigation(self.ledger.directory)["ok"])

    def test_invalid_wall_limit_is_rejected(self):
        for seconds in (float("nan"), float("inf"), -1):
            with self.assertRaises(ValueError):
                self.budget(wall_seconds=seconds)

    def test_zero_wall_limit_stops_without_launching(self):
        self.budget(wall_seconds=0)
        result = self.run_loop()
        self.assertEqual(result["steps"], [])
        self.assertEqual(result["reason"], "budget exhausted: wall_seconds")
        self.assertFalse(self.runner.calls)

    def test_invalid_timeout_never_launches(self):
        self.budget(2)
        for timeout in [0, -1, float("inf"), float("nan")]:
            with self.assertRaises(scheduler.SchedulerError):
                self.run_loop(timeout=timeout)
            self.assertFalse(self.runner.calls)

    def test_prompts_work_from_an_unrelated_directory(self):
        self.budget(2)
        self.run_loop(project=self.root / "some project")
        p, c = [r["prompt"] for r in self.runner.calls]
        self.assertIn(str((self.root / "some project").resolve()), p)
        for prompt in (p, c):
            self.assertIn(str((_paths.SCRIPTS / "mathproof.py").resolve()), prompt)
            self.assertIn("check_seq", prompt)

    def test_prompt_and_transcript_must_be_available_for_replay(self):
        self.budget(1)
        self.run_loop()
        record = next(e["data"] for e in self.ledger.read() if e["kind"] == "agent_run")
        self.assertTrue(replay.verify_investigation(self.ledger.directory)["ok"])
        for key in ("prompt_hash", "transcript_ref"):
            stored = self.ledger.artifacts_dir / record[key]
            held = self.root / "aside"
            stored.rename(held)
            try:
                r = replay.verify_investigation(self.ledger.directory)
                self.assertFalse(r["ok"])
                self.assertIn("agent_run." + key, r["differences"][0]["detail"])
            finally:
                held.rename(stored)

    def test_borrowed_challenger_context_does_not_count_after_exit(self):
        self.budget(2)
        self.run_loop(runner=FakeRunner({"prover": write_proof}))
        audit_latest(self.ledger, "ctx-1")
        self.assertIn("self-declared", self.run_loop()["audits"][0]["label"])

    def test_an_errored_challenger_does_not_get_a_completion_label(self):
        self.budget(2)
        result = self.run_loop(runner=FakeRunner({"prover": write_proof, "challenger": audit_latest},
                                                 outcomes=["completed", "error"]))
        self.assertIn("self-declared", result["audits"][0]["label"])


class HandoffTests(LoopCase):
    def setUp(self):
        super().setUp()
        statement.record_statement(self.ledger, CLAIM, "sum_one", "1 + 1 = 2")
        self.record = statement.load(self.ledger, CLAIM)
        self.budget(2)

    def attempt(self, *, polarity="claim", weaker=False, wrong_seq=False, wrong_proof=False,
                conflict=False, cancelled=False, flaw=False, missing=False, wrong_report=False, outcomes=()):
        def propose(ledger, ctx):
            source = statement.solution_prefix(self.record, polarity) + b"  rfl\n"
            if weaker:
                source = source.replace(b"1 + 1 = 2", b"True")
            name = statement.target(self.record, polarity)
            report = {"request": {"target_decl": "other" if wrong_report else name, "polarity": polarity},
                      "status": "PASS", "declarations": [{"name": name, "kind": "theorem", "type": "T"}]}
            data = {"artifact": ledger.put_artifact(source), "target_decl": name, "type": "T",
                    "polarity": polarity, "result": "pass", "report_hash": ledger.put_artifact(json.dumps(report).encode()),
                    "pins": {}, "tier": "local"}
            gate = {"context_id": ctx, "role": "gate", "kind": "runner"}
            if conflict:
                ledger.append("check", CLAIM, dict(data, polarity="negation"), gate)
            if cancelled:
                ledger.append("check", CLAIM, dict(data, result="fail"), gate)
            check = ledger.append("check", CLAIM, data, gate)
            ledger.append("informal_proof", CLAIM,
                          {"artifact": ledger.put_artifact(b"By computation."), "author_context": ctx,
                           "check_seq": check["seq"]}, agent(ctx))

        def challenge(ledger, ctx):
            proof = [e for e in ledger.read() if e["kind"] == "informal_proof"][-1]["data"]
            ledger.append("informal_audit", CLAIM,
                          {"proof_hash": ledger.put_artifact(b"Something else") if wrong_proof else proof["artifact"],
                           "auditor": ctx,
                           "check_seq": proof["check_seq"] + int(wrong_seq),
                           "result": "flaw" if flaw else "no-flaw"}, agent(ctx))

        runner = FakeRunner({"prover": propose, "challenger": challenge}, outcomes=outcomes)
        if missing:
            runner(self.ledger, "p", "prover", claim=CLAIM)
            runner(self.ledger, "c", "challenger", claim=CLAIM)
            (self.ledger.artifacts_dir / self.ledger.read()[-1]["data"]["transcript_ref"]).rename(self.root / "held")
        return self.run_loop(runner=runner)

    def test_ready_at_last_attempt_is_not_proved(self):
        result = self.attempt()
        self.assertEqual((result["outcome"], result["headline"], result["verdict"]),
                         ("ready-for-review", "kernel-passed-local", "UNVERIFIED"))
        self.assertEqual(result["candidate"]["polarity"], "claim")
        self.assertNotIn("budget_stop", self.kinds_after(0))

    def test_checked_negation_keeps_its_polarity(self):
        result = self.attempt(polarity="negation")
        self.assertEqual(result["candidate"]["polarity"], "negation")
        self.assertEqual(result["verdict"], "UNVERIFIED")

    def test_reject_unrelated_incomplete_or_disputed_reviews(self):
        for key in ("weaker", "wrong_seq", "wrong_proof", "conflict", "cancelled", "flaw", "missing", "wrong_report", "outcomes"):
            with self.subTest(key=key):
                self.setUp()
                r = self.attempt(**{key: ["completed", "timeout"] if key == "outcomes" else True})
                self.assertEqual(r["outcome"], "stopped")
                self.assertIsNone(r["candidate"])
                self.assertTrue(r["open_items"])

    def test_late_failure_during_review_prevents_handoff(self):
        get = self.ledger.get_artifact
        def read(digest):
            b = get(digest)
            if b == b"By computation." and self.ledger.read()[-1]["kind"] == "agent_run":
                check = next(e for e in self.ledger.read() if e["kind"] == "check")
                self.ledger.append("check", CLAIM, dict(check["data"], result="fail"), check["actor"])
            return b
        with patch.object(self.ledger, "get_artifact", side_effect=read):
            result = self.attempt()
        self.assertIsNone(result["candidate"])
        self.assertEqual(result["headline"], "unresolved")

    def test_late_change_reopens_a_candidate(self):
        self.assertEqual(self.attempt()["outcome"], "ready-for-review")
        self.ledger.append("assumption", CLAIM, {"text": "new", "change": "add", "standing": "given",
                                                 "origin": "author"}, CLI)
        self.assertEqual(self.run_loop()["outcome"], "stopped")
