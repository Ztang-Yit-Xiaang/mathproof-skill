"""Direct checks of Loop 1's snapshot, record, and audit boundaries."""

from contextlib import redirect_stdout
from copy import deepcopy
import io
from unittest.mock import patch

from _paths import ROOT  # noqa: F401 (puts skill/scripts on the path)
from mathproof_core import budget, cli
from mathproof_core.status import derive_status
from test_scheduler_stub import CLAIM, CLI, FakeRunner, LoopCase, Policy, agent, audit_latest, write_proof


class SchedulerEdgeTests(LoopCase):
    def test_nested_policy_mutations_do_not_reach_shared_status_or_budget(self):
        self.budget(2)
        shared = derive_status(self.ledger.read(), CLAIM, {})
        original = deepcopy(shared)

        class Meddler:
            def next_step(self, view):
                view["status"]["axes"]["fidelity"]["scope"] = "forged"
                view["status"]["warnings"].append("forged")
                view["budget"]["budget"]["attempts"] = 100
                return {"action": "stop", "reason": "done"}

        result = self.run_loop(Meddler(), status_fn=lambda *args: shared)
        self.assertEqual(shared, original)
        self.assertEqual(budget.state(self.ledger)["budget"]["attempts"], 2)
        self.assertEqual(result["reason"], "policy: done")

    def test_steps_use_new_ledger_records_instead_of_runner_return_values(self):
        self.budget(2)
        runner = FakeRunner()
        runner(self.ledger, "earlier proof", "prover", claim=CLAIM)

        def misleading(*args, **kwargs):
            runner(*args, **kwargs)
            return {"role": "prover", "context_id": "invented", "outcome": "error"}

        result = self.run_loop(runner=misleading)
        self.assertEqual(result["steps"], [{"role": "challenger", "context_id": "ctx-1",
                                           "outcome": "completed"}])

    def test_audit_contexts_come_from_actors_instead_of_payload_labels(self):
        self.budget(2)

        def proof(ledger, context):
            artifact = ledger.put_artifact(b"proof")
            ledger.append("informal_proof", CLAIM, {"artifact": artifact, "author_context": "claimed-author"},
                          agent(context))

        def audit(ledger, context):
            artifact = next(e["data"]["artifact"] for e in ledger.read() if e["kind"] == "informal_proof")
            ledger.append("informal_audit", CLAIM,
                          {"proof_hash": artifact, "result": "no-flaw", "auditor": "claimed-auditor"},
                          agent(context))

        result = self.run_loop(runner=FakeRunner({"prover": proof, "challenger": audit}))
        self.assertEqual(result["audits"], [{"proof": self.ledger.artifact_hash(b"proof"),
                                             "author_context": "ctx-0", "auditor_context": "ctx-1",
                                             "result": "no-flaw",
                                             "label": "audited in a separate runner context (unsigned)"}])

    def test_another_claims_challenger_does_not_grant_an_audit_label(self):
        self.budget(3)
        self.ledger.append("claim_created", "inv/c2", {"text": "Another claim.", "kind": "theorem"}, CLI)
        write_proof(self.ledger, "author")
        FakeRunner()(self.ledger, "other challenge", "challenger", claim="inv/c2")
        audit_latest(self.ledger, "ctx-0")
        policy = Policy([])
        result = self.run_loop(policy)
        self.assertEqual(policy.views[0]["runs"], [])
        self.assertEqual([a["label"] for a in result["audits"]], ["self-declared audit outside the runner"])

    def test_plain_cli_prints_audits_and_forwards_runner_options(self):
        self.budget(2)
        runner = FakeRunner({"prover": write_proof, "challenger": audit_latest})
        output = io.StringIO()
        with patch.object(cli, "start_agent", runner), redirect_stdout(output):
            code = cli.main(["loop", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                             "--adapter", "echo", "--model", "fast", "--timeout", "17"])
        self.assertEqual(code, 0)
        lines = output.getvalue().splitlines()
        self.assertEqual(lines[:2], ["outcome: stopped", "reason: budget exhausted: attempts"])
        self.assertTrue(lines[2].startswith("headline: "))
        self.assertEqual(lines[3:5], ["steps: prover, challenger",
                                     "audit: audited in a separate runner context (unsigned) (no-flaw)"])
        self.assertEqual(lines[5:], budget.open_items(self.ledger)[CLAIM])
        self.assertEqual([(c["adapter"], c["model"], c["timeout"]) for c in runner.calls],
                         [("echo", "fast", 17.0), ("echo", "fast", 17.0)])
