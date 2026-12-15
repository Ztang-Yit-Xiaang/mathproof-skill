"""S5.3.T2.1: the Loop 1 core with stub agents (`mathproof_core.scheduler`).

`scheduler.run(ledger, claim, policy=None, *, env=None, runner=agent_runner.start, adapter="claude",
model=None, timeout=600, status_fn=derive_status)` alternates a prover and a fresh-context
challenger around one claim. It returns
`{"outcome", "reason", "headline", "steps", "open_items", "audits", "informal", "candidate", "verdict", "lean_status"}`.

- It refuses (SchedulerError, nothing written) an unknown claim or a ledger with no budget.
- Before each step it derives status with `status_fn(ledger.read(), claim, env or {})`. Headline
  `established` ends the loop as `proved`. Partial and conditional outcomes preserve the headline.
  `refuted-certified` ends it as `refuted`. The reason names the headline.
- If `budget.state(ledger)["exhausted"]` is set, the loop stops with reason
  `budget exhausted: <reason>`. A BudgetExhausted raised by the runner stops it the same way, with
  its first line as the reason.
- Otherwise it asks the policy: `policy.next_step(view)` where `view` is a fresh read-only snapshot
  `{"claim", "status", "runs", "budget"}`. `runs` lists this claim's agent runs as
  `{"role", "context_id", "outcome"}` in ledger order. The policy gets no ledger. It must return
  `{"action": "prove" | "challenge" | "stop", "prompt": str, "tools": [str], "reason": str}`
  (`prompt` and `tools` are needed only to run). A step of another shape, or a policy that raises,
  stops the loop with a reason starting `policy error`. `stop` stops with `policy: <reason>`.
- `prove` and `challenge` call `runner(ledger, prompt, role, tools, adapter=..., model=...,
  claim=claim, timeout=...)` with role `prover` or `challenger`. Each call is a fresh context whose
  `agent_run` the runner records. A RunnerError stops with `runner error: ...`; a call that records
  no new agent_run stops with `runner recorded no run`.
- When the outcome is `stopped`, the loop records the stop with `budget.stop` scoped to this claim;
  `open_items` lists this claim's open items. The loop itself writes no other event: status-bearing
  events come only from the agents through the gate and the CLI, as before.
- `audits` lists each informal audit of this claim's informal proofs with
  `{"proof", "author_context", "auditor_context", "result", "label"}`; label is
  `audited in a separate runner context (unsigned)` when the auditor's context is a challenger run's
  and differs from the author's, `audited in the author's context` when they are equal, and
  `self-declared audit outside the runner` otherwise. `informal` is the status axis.

The default policy `AlternatingPolicy` proves first, challenges after a completed prover run, retries
the prover after a failed one, and proves after a challenge. A completed, proof-specific review
of a checked frozen target can end the loop as ready-for-review. Its prompts name the claim, the ledger directory and the role.

`mathproof loop --dir D --claim C [--adapter A] [--model M] [--timeout S] [--json]` runs it with
real agents and prints the outcome, reason, steps and audit labels; exit 0 when the loop finished,
1 when it was refused.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from _paths import SCRIPTS
from mathproof_core import agent_runner, budget, scheduler
from mathproof_core.events import STATUS_BEARING_KINDS
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status
from test_agent_runner import RunnerCase

LAUNCHER = SCRIPTS / "mathproof.py"
CLAIM = "inv/c1"
CLI = {"context_id": "setup", "role": "cli", "kind": "self-declared"}


class FakeRunner:
    """Stands in for agent_runner.start: a scripted agent per role, then the runner's own record."""

    def __init__(self, actions=None, outcomes=()):
        self.calls, self.actions, self.outcomes = [], actions or {}, list(outcomes)

    def __call__(self, ledger, prompt, role, tools=(), *, adapter="claude", model=None, claim=None, timeout=600):
        budget.refuse_if_exhausted(ledger)
        context = f"ctx-{len(self.calls)}"
        self.calls.append({"prompt": prompt, "role": role, "tools": list(tools), "claim": claim,
                           "adapter": adapter, "model": model, "timeout": timeout, "context": context})
        if role in self.actions:
            self.actions[role](ledger, context)
        outcome = self.outcomes.pop(0) if self.outcomes else "completed"
        record = {"context_id": context, "role": role, "adapter": adapter, "model": model,
                  "prompt_hash": ledger.put_artifact(prompt.encode("utf-8")),
                  "transcript_ref": ledger.put_artifact(b"{}"), "tools": list(tools), "outcome": outcome,
                  "seconds": 0.0, "authority": "none"}
        ledger.append("agent_run", claim, record, {"context_id": context, "role": "runner", "kind": "runner"})
        return record

    def roles(self):
        return [c["role"] for c in self.calls]


def agent(context):
    return {"context_id": context, "role": "cli", "kind": "self-declared"}


def write_proof(ledger, context):
    artifact = ledger.put_artifact(f"proof by {context}".encode("utf-8"))
    ledger.append("informal_proof", CLAIM, {"artifact": artifact, "author_context": context}, agent(context))


def audit_latest(ledger, context, result="no-flaw"):
    proof = [e for e in ledger.read() if e["kind"] == "informal_proof"][-1]["data"]["artifact"]
    ledger.append("informal_audit", CLAIM, {"proof_hash": proof, "result": result, "auditor": context},
                  agent(context))


def headline_after(role, headline):
    """derive_status, with the headline forced once an agent run of this role is recorded."""
    def status(events, claim, env):
        derived = derive_status(events, claim, env)
        if any(e["kind"] == "agent_run" and e["data"]["role"] == role for e in events):
            derived = dict(derived, headline=headline)
        return derived
    return status


class Policy:
    def __init__(self, steps):
        self.steps, self.views = list(steps), []

    def next_step(self, view):
        self.views.append(view)
        step = self.steps.pop(0) if self.steps else {"action": "stop", "reason": "done"}
        if isinstance(step, Exception):
            raise step
        return step


def prove(prompt="p"):
    return {"action": "prove", "prompt": prompt, "tools": ["Bash"], "reason": "r"}


class LoopCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ledger = Ledger.init(self.root / "inv")
        self.ledger.append("claim_created", CLAIM, {"text": "1 + 1 = 2.", "kind": "theorem"}, CLI)

    def budget(self, attempts=4, **kw):
        budget.set_budget(self.ledger, attempts, **kw)

    def run_loop(self, policy=None, runner=None, **kw):
        self.runner = runner or FakeRunner()
        return scheduler.run(self.ledger, CLAIM, policy, runner=self.runner, **kw)

    def kinds_after(self, seq):
        return [e["kind"] for e in self.ledger.read() if e["seq"] > seq]


class RefusalTests(LoopCase):
    def test_no_budget_is_refused_and_writes_nothing(self):
        before = len(self.ledger.read())
        # Bound the negative test even if the no-budget guard is removed.
        # The default policy would otherwise run an unlimited series of stubs.
        def unexpected_run(*args, **kwargs):
            self.fail("the runner was called without a budget")

        with self.assertRaises(scheduler.SchedulerError):
            self.run_loop(runner=unexpected_run)
        self.assertEqual(len(self.ledger.read()), before)

    def test_an_unknown_claim_is_refused(self):
        self.budget()
        with self.assertRaises(scheduler.SchedulerError):
            scheduler.run(self.ledger, "inv/nope", runner=FakeRunner())


class TerminationTests(LoopCase):
    def test_the_default_policy_runs_until_the_attempt_budget(self):
        self.budget(4)
        result = self.run_loop()
        self.assertEqual(self.runner.roles(), ["prover", "challenger", "prover", "challenger"])
        self.assertEqual((result["outcome"], result["reason"]), ("stopped", "budget exhausted: attempts"))

    def test_a_stop_is_recorded_with_open_items(self):
        self.budget(2)
        result = self.run_loop()
        stops = [e for e in self.ledger.read() if e["kind"] == "budget_stop"]
        self.assertEqual([(e["claim"], e["data"]["reason"]) for e in stops], [(CLAIM, "budget exhausted: attempts")])
        self.assertEqual(result["open_items"], stops[0]["data"]["open_items"])
        self.assertTrue(result["open_items"])

    def test_no_progress_stops_the_loop(self):
        self.budget(10, stop_after_no_progress=3)
        result = self.run_loop()
        self.assertEqual(len(self.runner.calls), 3)
        self.assertEqual(result["reason"], "budget exhausted: no_progress")

    def test_an_exhausted_budget_runs_nothing(self):
        self.budget(1)
        FakeRunner()(self.ledger, "p", "prover", claim=CLAIM)
        result = self.run_loop()
        self.assertEqual(self.runner.calls, [])
        self.assertEqual(result["outcome"], "stopped")

    def test_an_exhausted_budget_is_not_offered_to_the_policy(self):
        self.budget(1)
        policy = Policy([prove(), prove()])
        result = self.run_loop(policy)
        self.assertEqual((len(policy.views), len(self.runner.calls)), (1, 1))
        self.assertEqual(result["reason"], "budget exhausted: attempts")

    def test_budget_exhausted_from_the_runner_stops_the_loop(self):
        self.budget(5)

        def refusing(*args, **kw):
            raise budget.BudgetExhausted("budget exhausted: wall_seconds\ninv/c1: open")
        result = scheduler.run(self.ledger, CLAIM, runner=refusing)
        self.assertEqual((result["outcome"], result["reason"]), ("stopped", "budget exhausted: wall_seconds"))

    def test_a_proved_headline_ends_the_loop(self):
        self.budget(10)
        result = self.run_loop(status_fn=headline_after("challenger", "established"))
        self.assertEqual(self.runner.roles(), ["prover", "challenger"])
        self.assertEqual((result["outcome"], result["headline"]), ("proved", "established"))
        self.assertIn("established", result["reason"])
        self.assertNotIn("budget_stop", [e["kind"] for e in self.ledger.read()])

    def test_partial_and_conditional_outcomes_keep_the_qualification(self):
        for headline in ("established(partial)", "conditional"):
            with self.subTest(headline=headline):
                self.setUp()
                self.budget(10)
                result = self.run_loop(status_fn=headline_after("prover", headline))
                self.assertEqual((result["outcome"], result["headline"]), (headline, headline))
                self.assertEqual(len(self.runner.calls), 1)

    def test_a_refuted_certified_headline_is_refuted(self):
        self.budget(10)
        result = self.run_loop(status_fn=headline_after("challenger", "refuted-certified"))
        self.assertEqual(result["outcome"], "refuted")

    def test_other_headlines_do_not_end_the_loop(self):
        for headline in ("judged-unreviewed", "lean-checked", "judge-rejected", "conflict", "conjecture"):
            with self.subTest(headline=headline):
                self.setUp()
                self.budget(3)
                result = self.run_loop(status_fn=headline_after("prover", headline))
                self.assertEqual((result["outcome"], len(self.runner.calls)), ("stopped", 3))

    def test_an_already_proved_claim_runs_nothing(self):
        self.budget(5)
        result = self.run_loop(status_fn=lambda events, claim, env: dict(derive_status(events, claim, env),
                                                                           headline="established"))
        self.assertEqual((result["outcome"], self.runner.calls, result["steps"]), ("proved", [], []))

    def test_the_env_reaches_the_status_function(self):
        self.budget(1)
        seen = []
        self.run_loop(env={"judged": ["x"]}, status_fn=lambda events, claim, env: seen.append(env)
                      or derive_status(events, claim, {}))
        self.assertTrue(seen)
        self.assertTrue(all(env == {"judged": ["x"]} for env in seen))

    def test_a_runner_that_records_nothing_stops_the_loop(self):
        self.budget(5)
        result = scheduler.run(self.ledger, CLAIM, runner=lambda *a, **k: {"context_id": "x", "outcome": "completed"})
        self.assertEqual((result["outcome"], result["reason"]), ("stopped", "runner recorded no run"))

    def test_a_runner_error_stops_the_loop(self):
        self.budget(5)

        def broken(*args, **kw):
            raise agent_runner.RunnerError("no such CLI")
        result = scheduler.run(self.ledger, CLAIM, runner=broken)
        self.assertEqual(result["outcome"], "stopped")
        self.assertTrue(result["reason"].startswith("runner error"), result["reason"])
        self.assertIn("no such CLI", result["reason"])


class LivenessTests(LoopCase):
    def test_a_failed_prover_run_is_retried_before_the_challenge(self):
        self.budget(4)
        self.run_loop(runner=FakeRunner(outcomes=["error", "completed", "completed", "completed"]))
        self.assertEqual(self.runner.roles(), ["prover", "prover", "challenger", "prover"])

    def test_steps_record_role_context_and_outcome(self):
        self.budget(2)
        result = self.run_loop(runner=FakeRunner(outcomes=["timeout"]))
        self.assertEqual(result["steps"], [{"role": "prover", "context_id": "ctx-0", "outcome": "timeout"},
                                           {"role": "prover", "context_id": "ctx-1", "outcome": "completed"}])

    def test_every_step_is_a_fresh_context(self):
        self.budget(4)
        result = self.run_loop()
        contexts = [s["context_id"] for s in result["steps"]]
        self.assertEqual(len(set(contexts)), 4)

    def test_default_prompts_name_claim_ledger_and_role(self):
        self.budget(2)
        self.run_loop()
        for call in self.runner.calls:
            self.assertIn(CLAIM, call["prompt"])
            self.assertIn(str(self.ledger.directory.resolve()), call["prompt"])
            self.assertIn(call["role"], call["prompt"])
            self.assertEqual(call["claim"], CLAIM)
            self.assertTrue(call["tools"])
            self.assertTrue(all(isinstance(t, str) for t in call["tools"]))

    def test_runner_options_are_passed_through(self):
        self.budget(1)
        self.run_loop(adapter="claude", model="haiku", timeout=42)
        self.assertEqual({k: self.runner.calls[0][k] for k in ("adapter", "model", "timeout")},
                         {"adapter": "claude", "model": "haiku", "timeout": 42})


class PolicyTests(LoopCase):
    def test_a_custom_policy_drives_the_roles(self):
        self.budget(5)
        policy = Policy([prove(), prove(), {"action": "challenge", "prompt": "c", "tools": [], "reason": "r"}])
        result = self.run_loop(policy)
        self.assertEqual(self.runner.roles(), ["prover", "prover", "challenger"])
        self.assertEqual((result["outcome"], result["reason"]), ("stopped", "policy: done"))
        self.assertEqual([c["prompt"] for c in self.runner.calls], ["p", "p", "c"])

    def test_the_view_is_a_snapshot_without_the_ledger(self):
        self.budget(3)
        policy = Policy([prove(), prove()])
        self.run_loop(policy)
        first, second, third = policy.views
        self.assertEqual(set(first), {"claim", "status", "runs", "budget"})
        self.assertEqual(first["claim"], CLAIM)
        self.assertEqual(first["runs"], [])
        self.assertEqual(second["runs"], [{"role": "prover", "context_id": "ctx-0", "outcome": "completed"}])
        self.assertEqual(third["budget"]["attempts_used"], 2)
        self.assertFalse(any(isinstance(v, Ledger) for view in policy.views for v in view.values()))

    def test_mutating_the_view_changes_nothing(self):
        self.budget(3)

        class Meddler(Policy):
            def next_step(self, view):
                self.seen = getattr(self, "seen", []) + [len(view["runs"])]
                step = super().next_step(view)
                view["runs"].append({"role": "challenger", "context_id": "forged", "outcome": "completed"})
                view["status"]["headline"] = "established"
                return step
        policy = Meddler([prove(), prove()])
        result = self.run_loop(policy)
        self.assertEqual(policy.seen, [0, 1, 2])
        self.assertNotEqual(result["headline"], "established")
        self.assertEqual(result["outcome"], "stopped")

    def test_malformed_steps_stop_with_a_policy_error_and_run_nothing(self):
        for step in (None, "prove", {"action": "record", "prompt": "p", "tools": [], "reason": "r"},
                     {"action": "prove", "prompt": 3, "tools": [], "reason": "r"},
                     {"action": "prove", "prompt": "p", "tools": "Bash", "reason": "r"},
                     {"action": "prove", "prompt": "p", "tools": [1], "reason": "r"},
                     {"action": "stop", "reason": 5},
                     ValueError("boom")):
            with self.subTest(step=step):
                self.setUp()
                self.budget(3)
                seq = self.ledger.read()[-1]["seq"]
                result = self.run_loop(Policy([step]))
                self.assertEqual(result["outcome"], "stopped")
                self.assertTrue(result["reason"].startswith("policy error"), result["reason"])
                self.assertEqual(self.runner.calls, [])
                self.assertEqual(self.kinds_after(seq), ["budget_stop"])

    def test_the_loop_writes_only_runs_and_the_stop(self):
        self.budget(4)
        seq = self.ledger.read()[-1]["seq"]
        self.run_loop()
        kinds = self.kinds_after(seq)
        self.assertEqual(set(kinds), {"agent_run", "budget_stop"})
        self.assertNotIn("agent_run", STATUS_BEARING_KINDS)
        runs = [e for e in self.ledger.read() if e["kind"] == "agent_run"]
        self.assertTrue(all(e["actor"]["kind"] == "runner" for e in runs))


class AuditLabelTests(LoopCase):
    def test_a_challenger_audit_is_labeled_separate(self):
        self.budget(2)
        result = self.run_loop(runner=FakeRunner({"prover": write_proof, "challenger": audit_latest}))
        proof = [e for e in self.ledger.read() if e["kind"] == "informal_proof"][0]["data"]["artifact"]
        self.assertEqual(result["audits"], [{"proof": proof, "author_context": "ctx-0", "auditor_context": "ctx-1",
                                             "result": "no-flaw",
                                             "label": "audited in a separate runner context (unsigned)"}])
        self.assertEqual(result["informal"], derive_status(self.ledger.read(), CLAIM, {})["axes"]["informal"])

    def test_an_audit_by_the_author_is_labeled_so(self):
        self.budget(1)

        def both(ledger, context):
            write_proof(ledger, context)
            audit_latest(ledger, context)
        result = self.run_loop(runner=FakeRunner({"prover": both}))
        self.assertEqual([a["label"] for a in result["audits"]], ["audited in the author's context"])

    def test_an_audit_outside_the_runner_is_self_declared(self):
        self.budget(1)
        self.run_loop(runner=FakeRunner({"prover": write_proof}))
        audit_latest(self.ledger, "someone")
        self.budget(2)
        result = self.run_loop()
        self.assertEqual([a["label"] for a in result["audits"]], ["self-declared audit outside the runner"])

    def test_a_prover_context_auditing_another_proof_is_not_a_challenger_audit(self):
        self.budget(2)

        def audit_then_prove(ledger, context):
            if any(e["kind"] == "informal_proof" for e in ledger.read()):
                audit_latest(ledger, context)
            else:
                write_proof(ledger, context)
        result = self.run_loop(Policy([prove(), prove()]), runner=FakeRunner({"prover": audit_then_prove}))
        self.assertEqual([a["label"] for a in result["audits"]], ["self-declared audit outside the runner"])

    def test_a_flaw_is_reported(self):
        self.budget(2)
        result = self.run_loop(runner=FakeRunner({"prover": write_proof,
                                                  "challenger": lambda l, c: audit_latest(l, c, "flaw")}))
        self.assertEqual([a["result"] for a in result["audits"]], ["flaw"])


class RealRunnerTests(RunnerCase):
    """Through agent_runner.start and a fake `claude`: the runner, not the loop, records each run."""

    def setUp(self):
        super().setUp()
        self.ledger.append("claim_created", CLAIM, {"text": "1 + 1 = 2.", "kind": "theorem"}, CLI)
        budget.set_budget(self.ledger, 2)

    def test_challenger_runs_are_runner_recorded_in_fresh_contexts(self):
        result = scheduler.run(self.ledger, CLAIM)
        runs = self.runs()
        self.assertEqual([e["data"]["role"] for e in runs], ["prover", "challenger"])
        for event in runs:
            self.assertEqual(event["actor"], {"context_id": event["data"]["context_id"], "role": "runner",
                                              "kind": "runner"})
        self.assertNotEqual(runs[0]["data"]["context_id"], runs[1]["data"]["context_id"])
        self.assertEqual([c["context"] for c in self.calls()], [e["data"]["context_id"] for e in runs])
        self.assertEqual(result["outcome"], "stopped")

    def test_cli_runs_the_loop(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "loop", "--dir", str(self.root / "inv"),
                              "--claim", CLAIM], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("stopped", run.stdout)
        self.assertIn("budget exhausted: attempts", run.stdout)
        self.assertEqual(len(self.runs()), 2)

    def test_cli_json(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "loop", "--dir", str(self.root / "inv"),
                              "--claim", CLAIM, "--json"], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        result = json.loads(run.stdout)
        self.assertEqual([s["role"] for s in result["steps"]], ["prover", "challenger"])

    def test_cli_refuses_without_a_budget(self):
        other = Ledger.init(self.root / "other")
        other.append("claim_created", CLAIM, {"text": "t", "kind": "theorem"}, CLI)
        # The preflight must fail before needing any executable on PATH.
        run = subprocess.run([sys.executable, str(LAUNCHER), "loop", "--dir", str(self.root / "other"),
                              "--claim", CLAIM], capture_output=True, text=True, timeout=15,
                             env={**os.environ, "PATH": str(other.directory)})
        self.assertEqual(run.returncode, 1)
        self.assertIn("budget", run.stderr)
        self.assertEqual([e for e in other.read() if e["kind"] == "agent_run"], [])


if __name__ == "__main__":
    unittest.main()
