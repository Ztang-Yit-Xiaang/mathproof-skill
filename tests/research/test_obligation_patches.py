"""Objections survive rewrites until a checked, independently reviewed revision addresses them."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json

import _paths
from mathproof_core import budget, cli, packet, report, statement
from test_scheduler_stub import CLAIM, CLI, FakeRunner, LoopCase, Policy, agent, write_proof

GAP = {"location": "line 3", "obligation": "Prove the bound.", "repair_hint": "Expand the sum.",
       "next_action": "Check both endpoints."}


def invoke(*args):
    out = io.StringIO()
    with redirect_stdout(out), redirect_stderr(out):
        code = cli.main(list(args))
    return code, out.getvalue()


class PatchCase(LoopCase):
    def pending(self):
        code, text = invoke("obligations", "--dir", str(self.ledger.directory), "--claim", CLAIM, "--json")
        self.assertEqual(code, 0, text)
        return json.loads(text)

    def add(self, data):
        return invoke("event", "add", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                      "--kind", "informal_audit", "--data", json.dumps(data))


class RecordTests(PatchCase):
    def setUp(self):
        super().setUp()
        write_proof(self.ledger, "author")
        self.flaw = {"proof_hash": self.ledger.read()[-1]["data"]["artifact"],
                     "result": "flaw", "auditor": "reviewer"}

    def test_legacy_flaw_readable_but_new_cli_findings_require_structure(self):
        self.ledger.append("informal_audit", CLAIM, self.flaw, CLI)
        self.assertTrue(self.ledger.verify().ok)
        self.assertEqual(self.pending(), [])
        self.assertEqual(self.add(self.flaw)[0], 1)

    def test_malformed_or_misplaced_fields_rejected(self):
        for value in ([], {}, [None], [dict(GAP, location=" ")], [dict(GAP, id="chosen")],
                      [dict(GAP, obligation=42)], [dict(GAP, repair_hint="\x1b")],
                      [{k: v for k, v in GAP.items() if k != "next_action"}]):
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.ledger.append("informal_audit", CLAIM, dict(self.flaw, proof_obligation_patches=value), CLI)
        ref = "a" * 64 + ":1"
        for changes in ({"result": "no-flaw", "proof_obligation_patches": [GAP]},
                        {"resolves": [ref], "check_seq": 1, "proof_obligation_patches": [GAP]},
                        {"resolves": [ref], "result": "no-flaw"}):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.ledger.append("informal_audit", CLAIM, dict(self.flaw, **changes), CLI)
        for ids in ([], ref, [True], [ref, ref], [ref[:-1] + "0"], ["made-up"]):
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                self.ledger.append("informal_audit", CLAIM, dict(self.flaw, result="no-flaw",
                                   check_seq=1, resolves=ids), CLI)

    def test_cli_rejects_unrelated_evidence_without_appending(self):
        for change in ({"proof_hash": "a" * 64, "proof_obligation_patches": [GAP]},
                       {"result": "no-flaw", "check_seq": 1, "resolves": ["a" * 64 + ":1"]}):
            self.assertEqual(self.add(dict(self.flaw, **change))[0], 1)
        self.assertEqual(len(self.ledger.read()), 2)

    def test_unstructured_notes_remain_notes(self):
        self.ledger.append("note", CLAIM, {"resolves": "a historical annotation"}, CLI)
        self.assertTrue(self.ledger.verify().ok)
        self.assertEqual(self.pending(), [])

    def test_before_freeze_use_the_claim_hash_and_escape_text(self):
        gap = dict(GAP, location="# false <b>step</b>")
        code, out = self.add(dict(self.flaw, proof_obligation_patches=[gap]))
        self.assertEqual(code, 0, out)
        created, proof, flaw = self.ledger.read()
        item, = self.pending()
        self.assertEqual(item["statement_hash"], created["hash"])
        self.assertEqual(item["proof_hash"], proof["data"]["artifact"])
        self.assertEqual(item["id"], flaw["hash"] + ":1")
        self.assertIn(item["id"], out)
        for render in (packet.render_packet, report.render_report):
            page = render(self.ledger, CLAIM)
            self.assertIn(item["id"], page)
            self.assertNotIn("<b>", page)
            self.assertIn(GAP["repair_hint"], page)


class ResolutionTests(PatchCase):
    def setUp(self):
        super().setUp()
        statement.record_statement(self.ledger, CLAIM, "sum_one", "1 + 1 = 2")
        self.frozen = self.ledger.read()[-1]["data"]["artifact"]
        self.record = statement.load(self.ledger, CLAIM)
        self.budget(4)
        self.runner = FakeRunner({"prover": self.propose, "challenger": self.challenge})
        self.first = True
        self.resolve = [1]
        self.gaps = [GAP]

    def propose(self, ledger, ctx):
        name = statement.target(self.record, "claim")
        source = statement.solution_prefix(self.record, "claim") + b"  rfl\n"
        report_data = {"request": {"target_decl": name, "polarity": "claim"}, "status": "PASS",
                       "declarations": [{"name": name, "kind": "theorem", "type": "T"}]}
        self.check = ledger.append("check", CLAIM, {
            "artifact": ledger.put_artifact(source), "target_decl": name, "type": "T", "polarity": "claim",
            "result": "pass", "report_hash": ledger.put_artifact(json.dumps(report_data).encode()),
            "pins": {}, "tier": "local"}, {"context_id": ctx, "role": "gate", "kind": "runner"})
        self.proof = ledger.put_artifact(f"Argument by {ctx}".encode())
        ledger.append("informal_proof", CLAIM, {"artifact": self.proof, "author_context": ctx,
                      "check_seq": self.check["seq"]}, agent(ctx))

    def challenge(self, ledger, ctx):
        data = {"proof_hash": self.proof, "auditor": ctx, "check_seq": self.check["seq"]}
        if self.first:
            self.first = False
            self.finding = ledger.append("informal_audit", CLAIM, dict(data, result="flaw",
                                         proof_obligation_patches=self.gaps), agent(ctx))
        else:
            if self.resolve:
                data["resolves"] = [self.ref(i) for i in self.resolve]
            ledger.append("informal_audit", CLAIM, dict(data, result="no-flaw"), agent(ctx))

    def ref(self, index):
        return self.finding["hash"] + f":{index}"

    def test_fresh_review_names_the_finding_and_its_check(self):
        result = self.run_loop(runner=self.runner)
        self.assertEqual(result["outcome"], "ready-for-review")
        self.assertEqual(result["verdict"], "UNVERIFIED")
        self.assertEqual(result["candidate"]["check_seq"], self.check["seq"])
        self.assertEqual(self.pending(), [])
        self.assertNotIn(CLAIM, budget.open_items(self.ledger))
        self.assertIn("proof_obligation_patches", self.runner.calls[1]["prompt"])
        for call in self.runner.calls[2:]:
            self.assertIn(self.ref(1), call["prompt"])
            self.assertIn(GAP["next_action"], call["prompt"])
        self.assertIn("resolves", self.runner.calls[-1]["prompt"])

    def test_rewrite_and_unlinked_approval_do_not_close_a_finding(self):
        self.resolve = []
        result = self.run_loop(runner=self.runner)
        self.assertEqual(result["outcome"], "stopped")
        self.assertIsNone(result["candidate"])
        item, = self.pending()
        self.assertEqual(item["id"], self.ref(1))
        self.assertEqual(item["statement_hash"], self.frozen)
        self.assertEqual(item["proof_hash"], self.finding["data"]["proof_hash"])
        self.assertEqual(item["check_seq"], self.finding["data"]["check_seq"])
        self.assertIn(item["id"], " ".join(result["open_items"]))
        self.assertIn(item["id"], " ".join(budget.open_items(self.ledger)[CLAIM]))
        for render in (packet.render_packet, report.render_report):
            self.assertEqual(render(self.ledger, CLAIM).count(item["id"]), 1)
        self.assertTrue(self.ledger.verify().ok)

    def test_partial_resolution_survives_budget_stop_and_sibling_remains(self):
        self.gaps.append(dict(GAP, obligation="Prove the second bound."))
        result = self.run_loop(runner=self.runner)
        self.assertEqual(result["outcome"], "stopped")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(2)])
        self.assertNotIn(self.ref(1), " ".join(result["open_items"]))
        self.assertIn(self.ref(2), " ".join(result["open_items"]))
        self.budget(6)
        self.resolve = [2]
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "ready-for-review")
        self.assertEqual(self.pending(), [])
        self.assertNotIn(self.ref(2), report.render_report(self.ledger, CLAIM))

    def test_cli_resolution_waits_for_its_own_challenger_receipt(self):
        for role in ("prover", "challenger", "prover"):
            self.runner(self.ledger, "attempt", role, claim=CLAIM)
        data = {"proof_hash": self.proof, "result": "no-flaw", "check_seq": self.check["seq"],
                "auditor": "reader", "resolves": [self.ref(1)]}
        self.assertEqual(self.add(dict(data, resolves=[self.ref(2)]))[0], 1)
        self.assertEqual(self.add(dict(data, check_seq=self.finding["data"]["check_seq"]))[0], 1)
        code, msg = self.add(data)
        self.assertEqual(code, 0, msg)
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_missing_proof_note_gets_an_id_and_needs_review(self):
        code, msg = invoke("event", "add", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                           "--kind", "note", "--data", json.dumps({"proof_obligation_patches": [GAP]}))
        self.assertEqual(code, 0, msg)
        item, = self.pending()
        self.assertIsNone(item["proof_hash"])
        self.first = False
        self.finding = self.ledger.read()[-1]
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "ready-for-review")

    def test_unrelated_proof_and_failed_review_cannot_launder_a_resolution(self):
        self.runner.outcomes = ["completed"] * 3 + ["error"]
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        self.budget(6)
        self.resolve = []
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_different_target_declaration_in_the_original_check_blocks_resolution(self):
        original = self.propose
        def other_target(ledger, ctx):
            if not self.first:
                return original(ledger, ctx)
            self.check = ledger.append("check", CLAIM, {
                "artifact": ledger.put_artifact(b"other source"), "target_decl": "other",
                "polarity": "claim", "result": "fail", "report_hash": ledger.put_artifact(b"{}"),
                "pins": {}, "tier": "local"}, {"context_id": ctx, "role": "gate", "kind": "runner"})
            self.proof = ledger.put_artifact(b"First proof")
            ledger.append("informal_proof", CLAIM, {"artifact": self.proof, "author_context": ctx,
                          "check_seq": self.check["seq"]}, agent(ctx))
        self.runner.actions["prover"] = other_target
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_audit_cannot_replace_the_check_cited_by_the_original_proof(self):
        # A prior check really exists on this claim, but the disputed proof cites a different one.
        self.propose(self.ledger, "earlier")
        self.ledger.append("claim_created", "inv/other", {"text": "Other.", "kind": "lemma"}, CLI)
        foreign = self.ledger.append("check", "inv/other", self.check["data"], self.check["actor"])
        proof = self.ledger.put_artifact(b"Unrelated proof")
        self.ledger.append("informal_proof", CLAIM, {"artifact": proof, "author_context": "x",
                           "check_seq": foreign["seq"]}, agent("x"))
        self.finding = self.ledger.append("informal_audit", CLAIM, {
            "proof_hash": proof, "auditor": "reader", "check_seq": self.check["seq"],
            "result": "flaw", "proof_obligation_patches": [GAP]}, CLI)
        self.first = False
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        item, = self.pending()
        self.assertEqual(item["id"], self.ref(1))
        self.assertEqual(item["check_seq"], foreign["seq"])
        self.assertIn("problem", item)

    def test_prior_local_check_cannot_be_substituted_even_on_the_same_target(self):
        self.propose(self.ledger, "first")
        earlier = self.check["seq"]
        self.propose(self.ledger, "second")
        self.finding = self.ledger.append("informal_audit", CLAIM, {
            "proof_hash": self.proof, "auditor": "reader", "check_seq": earlier,
            "result": "flaw", "proof_obligation_patches": [GAP]}, CLI)
        self.first = False
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_later_missing_review_transcript_reopens_the_objection(self):
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "ready-for-review")
        receipt = self.ledger.read()[-1]
        (self.ledger.artifacts_dir / receipt["data"]["transcript_ref"]).rename(self.root / "held")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_unknown_reference_does_not_complete_an_otherwise_good_pair(self):
        self.resolve = [1, 2]
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "stopped")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_reopen_when_the_checked_evidence_changes(self):
        self.assertEqual(self.run_loop(runner=self.runner)["outcome"], "ready-for-review")
        self.ledger.append("check", CLAIM, dict(self.check["data"], result="fail"), self.check["actor"])
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])

    def test_self_declared_approval_cannot_close(self):
        for role in ("prover", "challenger", "prover"):
            self.runner(self.ledger, "attempt", role, claim=CLAIM)
        self.challenge(self.ledger, "outside")
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])
        policy = Policy([])
        self.run_loop(policy)
        self.assertEqual(policy.views[0]["obligations"][0]["id"], self.ref(1))

    def test_wrong_claim_cannot_resolve_a_finding(self):
        self.ledger.append("claim_created", "inv/other", {"text": "Other.", "kind": "lemma"}, CLI)
        for role in ("prover", "challenger"):
            self.runner(self.ledger, "attempt", role, claim=CLAIM)
        self.ledger.append("informal_audit", "inv/other", {"proof_hash": self.proof, "auditor": "reader",
                           "result": "no-flaw", "check_seq": self.check["seq"], "resolves": [self.ref(1)]}, CLI)
        self.assertEqual([p["id"] for p in self.pending()], [self.ref(1)])
        self.assertNotIn(self.ref(1), " ".join(budget.open_items(self.ledger)["inv/other"]))
