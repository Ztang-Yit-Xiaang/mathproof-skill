"""S5.4.T1: the budget ledger and refusal (IF-budget-v0; REQ-074, REQ-009, REQ-076).

A budget is recorded once per investigation (`budget set`), and the latest one counts. Attempts are
agent runs when the runner launched agents (the budget is then enforced by the runner), and checks
otherwise (the budget is then labeled advisory: nothing stops an agent working outside the CLI).
Progress is a new passing check. An exhausted budget refuses the next agent run, `check`, and
`experiment run`. `budget stop` records a stop on every open claim, listing what is unresolved, and
flags an early stop: budget left and progress in the last attempt.
"""

import json
import os
import subprocess
import sys
import unittest

from _paths import ROOT
from test_agent_runner import RunnerCase
from mathproof_core import agent_runner, budget
from mathproof_core.report import render_report
from mathproof_core.status import derive_status

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"
CLI = {"context_id": "t", "role": "cli", "kind": "self-declared"}
GATE = {"context_id": "t", "role": "gate", "kind": "runner"}


class BudgetCase(RunnerCase):
    def setUp(self):
        super().setUp()
        for name in ("inv/a", "inv/b"):
            self.ledger.append("claim_created", name, {"text": f"Claim {name}.", "kind": "theorem"}, CLI)

    def check(self, claim="inv/a", result="fail", polarity="claim"):
        self.ledger.append("check", claim, {"artifact": "a" * 64, "target_decl": "t", "polarity": polarity,
                                            "result": result, "report_hash": "b" * 64, "pins": {}, "tier": "local"}, GATE)

    def cli(self, *args):
        return subprocess.run([sys.executable, str(LAUNCHER), *args], capture_output=True, text=True,
                              env=os.environ.copy())

    def stops(self):
        return [e for e in self.ledger.read() if e["kind"] == "budget_stop"]


class SetTests(BudgetCase):
    def test_budget_is_recorded_and_latest_counts(self):
        budget.set_budget(self.ledger, attempts=3)
        budget.set_budget(self.ledger, attempts=5, wall_seconds=600, stop_after_no_progress=2)
        state = budget.state(self.ledger)
        self.assertEqual(state["budget"]["attempts"], 5)
        self.assertEqual(state["budget"]["wall_seconds"], 600)
        self.assertEqual(state["budget"]["stop_after_no_progress"], 2)
        self.assertEqual([e["claim"] for e in self.ledger.read() if e["kind"] == "budget"], [None, None])

    def test_no_budget(self):
        state = budget.state(self.ledger)
        self.assertIsNone(state["budget"])
        self.assertIsNone(state["exhausted"])
        budget.refuse_if_exhausted(self.ledger)  # nothing to enforce

    def test_attempts_must_be_positive(self):
        with self.assertRaises(ValueError):
            budget.set_budget(self.ledger, attempts=0)

    def test_budget_cannot_be_added_by_hand(self):
        run = self.cli("event", "add", "--dir", str(self.ledger.directory), "--kind", "budget",
                       "--data", json.dumps({"attempts": 99}))
        self.assertNotEqual(run.returncode, 0)


class RunnerEnforcementTests(BudgetCase):
    def test_attempt_n_plus_one_is_refused_and_lists_unresolved_items(self):
        budget.set_budget(self.ledger, attempts=2)
        agent_runner.start(self.ledger, "p", "prover")
        agent_runner.start(self.ledger, "p", "prover")
        with self.assertRaises(budget.BudgetExhausted) as caught:
            agent_runner.start(self.ledger, "p", "prover")
        self.assertIn("attempts", str(caught.exception))
        self.assertIn("inv/a", str(caught.exception))
        self.assertIn("inv/b", str(caught.exception))
        self.assertEqual(len(self.calls()), 2)  # the third agent was never launched
        state = budget.state(self.ledger)
        self.assertEqual((state["enforced"], state["attempts_used"], state["exhausted"]), ("runner", 2, "attempts"))

    def test_runner_seconds_count_toward_the_wall_budget(self):
        budget.set_budget(self.ledger, attempts=10, wall_seconds=1)
        self.patch_env({"FAKE_SLEEP": "1.2"})
        agent_runner.start(self.ledger, "p", "prover")
        self.assertEqual(budget.state(self.ledger)["exhausted"], "wall_seconds")
        with self.assertRaises(budget.BudgetExhausted):
            agent_runner.start(self.ledger, "p", "prover")

    def test_no_progress_stops_after_k_attempts(self):
        budget.set_budget(self.ledger, attempts=10, stop_after_no_progress=2)
        # An agent's checks are recorded before the runner records its run.
        self.check(result="pass", polarity="step")
        agent_runner.start(self.ledger, "p", "prover")  # attempt 1 made progress
        self.assertEqual(budget.state(self.ledger)["no_progress"], 0)
        agent_runner.start(self.ledger, "p", "prover")
        self.assertEqual(budget.state(self.ledger)["no_progress"], 1)
        self.check(result="fail")  # a failing check is not progress
        agent_runner.start(self.ledger, "p", "prover")
        state = budget.state(self.ledger)
        self.assertEqual((state["no_progress"], state["exhausted"]), (2, "no_progress"))

    def test_cli_agent_run_exits_three_when_refused(self):
        budget.set_budget(self.ledger, attempts=1)
        agent_runner.start(self.ledger, "p", "prover")
        run = self.cli("agent", "run", "--dir", str(self.ledger.directory), "--role", "prover", "--prompt", "p")
        self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
        self.assertIn("budget", run.stderr.lower())
        self.assertNotIn("Traceback", run.stderr)


class MalformedEventTests(BudgetCase):
    def test_a_malformed_check_is_ignored_not_fatal(self):
        budget.set_budget(self.ledger, attempts=2)
        bad = {"seq": 99, "prev": "0" * 64, "ts": "2026-01-01T00:00:00Z", "actor": GATE, "kind": "check",
               "claim": "inv/a", "data": {"artifact": "a" * 64}}  # written by hand: fields missing
        with (self.ledger.directory / "events.jsonl").open("a", encoding="utf-8") as handle:
            handle.write(json.dumps(bad) + "\n")
        self.assertEqual(budget.state(self.ledger)["attempts_used"], 0)
        self.assertEqual(sorted(budget.open_items(self.ledger)), ["inv/a", "inv/b"])


class AdvisoryTests(BudgetCase):
    def test_without_runner_label_reads_advisory_and_checks_count(self):
        budget.set_budget(self.ledger, attempts=2)
        self.check()
        state = budget.state(self.ledger)
        self.assertEqual((state["enforced"], state["attempts_used"], state["exhausted"]), ("advisory", 1, None))
        self.check()
        self.assertEqual(budget.state(self.ledger)["exhausted"], "attempts")

    def test_show_prints_the_label(self):
        budget.set_budget(self.ledger, attempts=2)
        run = self.cli("budget", "show", "--dir", str(self.ledger.directory))
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("advisory", run.stdout)
        shown = json.loads(self.cli("budget", "show", "--dir", str(self.ledger.directory), "--json").stdout)
        self.assertEqual(shown["enforced"], "advisory")

    def test_cli_check_refused_before_lean_runs(self):
        budget.set_budget(self.ledger, attempts=1)
        self.check()
        proof = self.root / "P.lean"
        proof.write_text("theorem t : True := trivial\n", encoding="utf-8")
        run = self.cli("check", "--dir", str(self.ledger.directory), "--claim", "inv/a", "--decl", "t",
                       "--polarity", "claim", "--project", str(self.root / "no-project"), str(proof))
        self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
        self.assertIn("budget", run.stderr.lower())
        self.assertEqual(len([e for e in self.ledger.read() if e["kind"] == "check"]), 1)

    def test_cli_experiment_run_refused(self):
        budget.set_budget(self.ledger, attempts=1)
        self.check()
        code = self.root / "e.py"
        code.write_text("print('{}')\n", encoding="utf-8")
        run = self.cli("experiment", "run", "--dir", str(self.ledger.directory), "--claim", "inv/a",
                       "--code", str(code), "--lang", "python")
        self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
        self.assertEqual([e for e in self.ledger.read() if e["kind"] == "experiment"], [])


class StopTests(BudgetCase):
    def test_stop_event_lists_unresolved_items_on_each_open_claim(self):
        budget.set_budget(self.ledger, attempts=1)
        self.check("inv/a")
        budget.stop(self.ledger, "attempts used up")
        stops = self.stops()
        self.assertEqual(sorted(e["claim"] for e in stops), ["inv/a", "inv/b"])
        for event in stops:
            self.assertEqual(event["data"]["reason"], "attempts used up")
            self.assertTrue(event["data"]["open_items"])
            self.assertTrue(all(event["claim"] in item for item in event["data"]["open_items"]))
            self.assertFalse(event["data"]["early"])

    def test_stopped_search_is_unresolved_not_refuted(self):
        budget.set_budget(self.ledger, attempts=1)
        self.check("inv/a")
        budget.stop(self.ledger, "attempts used up")
        status = derive_status(self.ledger.read(), "inv/a", {})
        self.assertEqual(status["headline"], "unresolved")

    def test_claim_with_a_passing_proof_gets_no_stop(self):
        budget.set_budget(self.ledger, attempts=5)
        self.check("inv/a", result="pass")
        budget.stop(self.ledger, "done")
        self.assertEqual([e["claim"] for e in self.stops()], ["inv/b"])

    def test_early_stop_with_progress_is_flagged(self):
        budget.set_budget(self.ledger, attempts=5)
        agent_runner.start(self.ledger, "p", "prover")
        self.check("inv/a", result="pass", polarity="step")
        agent_runner.start(self.ledger, "p", "prover")  # a lemma proved in the last attempt
        budget.stop(self.ledger, "giving up")
        self.assertTrue(all(e["data"]["early"] for e in self.stops()))
        report = render_report(self.ledger, "inv/b")
        self.assertIn("early stop", report.lower())

    def test_stop_without_progress_is_not_early(self):
        budget.set_budget(self.ledger, attempts=5)
        agent_runner.start(self.ledger, "p", "prover")
        self.check("inv/a")
        budget.stop(self.ledger, "giving up")
        self.assertFalse(any(e["data"]["early"] for e in self.stops()))
        self.assertNotIn("early stop", render_report(self.ledger, "inv/b").lower())

    def test_cli_stop_prints_open_items(self):
        budget.set_budget(self.ledger, attempts=1)
        run = self.cli("budget", "stop", "--dir", str(self.ledger.directory), "--reason", "out of time", "--json")
        self.assertEqual(run.returncode, 0, run.stderr)
        printed = json.loads(run.stdout)
        self.assertEqual(sorted(printed["claims"]), ["inv/a", "inv/b"])
        self.assertIn("early", printed)


if __name__ == "__main__":
    unittest.main()
