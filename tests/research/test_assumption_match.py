"""S2.4.T1.2: binders of the frozen statement matched to recorded assumptions (REQ-018).

`binders` runs the witness driver on the frozen statement and records a gated `binders` event: each
leading binder's name, printed type, binder kind, whether it is a Prop, and `local_head` (its type is
headed by a constant the statement's preamble defines). A binder must be matched when it is a Prop
(a hypothesis), or a class argument with a local head (a class standing for a cited theorem, such as
`[Cited]`). Class arguments from a pinned library, such as `[Fintype n]`, and data binders need none.

An assumption event names the binder it records with `binder: {"index": i, "type": T}`; it matches
only while active (added and not removed) and only if T is the binder's printed type.

The assumptions axis reads `unknown` (no binders recorded for the frozen statement), `all-matched`,
`conditional` (only citations unmatched), or `unmatched` with the unmatched binders, citations marked
(S2.4.T1.3 adds `audit-failed` and proposed assumptions; see test_cost_audit). A judged claim with no
binders recorded misses "binder enumeration". With every other gate met, a judged proof is
`established` (or `established(partial)`) when all binders are matched, and `conditional`, naming the
citation, when only local classes are unmatched. An unmatched hypothesis misses "assumption match"
for either polarity, as does an unmatched citation for a refutation. The challenge and dependency
gates are still always missing, so the headline tests stub them as met by emptying
`status._NOT_YET`, as test_certify does for refuted-certified. GateCase signs a waiver of the cost
audit, which covers given assumptions.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from _paths import ROOT
from mathproof_core import statement as st
from mathproof_core import witness as wt
from mathproof_core.ledger import Ledger
from mathproof_core.report import render_report
from mathproof_core.status import derive_status

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"
CLI = {"context_id": "t", "role": "cli", "kind": "self-declared"}
GATE = {"context_id": "t", "role": "gate", "kind": "runner"}
CLAIM = "inv/t"
PROOF = "f" * 64

BINDERS = [
    {"name": "inst", "type": "Cited", "binder": "instance", "prop": True, "local_head": True},
    {"name": "n", "type": "ℕ", "binder": "explicit", "prop": False, "local_head": False},
    {"name": "inst", "type": "Fintype (Fin n)", "binder": "instance", "prop": False, "local_head": False},
    {"name": "a", "type": "1 ≤ n", "binder": "explicit", "prop": True, "local_head": False},
]


def no_lean(record, project):
    return {"type": None, "defined_in_statement": []}


def goal_runner(binders=BINDERS, error=None):
    def run(record, project):
        if error:
            raise wt.WitnessError(error)
        return {"goal": "∃ (_ : Cited) (n : ℕ) (_ : Fintype (Fin n)) (_ : 1 ≤ n), True", "binders": binders}
    return run


class Case(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.ledger = Ledger.init(self.root / "ledger")
        self.ledger.append("claim_created", CLAIM, {"text": "Cited theorem gives 1 = 2.", "kind": "theorem"}, CLI)
        self.statement, _ = st.record_statement(self.ledger, CLAIM, "t", "∀ [Cited] (n : ℕ), 1 ≤ n → (1 : ℕ) = 2",
                                                "class Cited : Prop", project="p", actor=CLI, compiler=no_lean)
        self.artifact = self.statement["data"]["artifact"]

    def tearDown(self):
        self.tmp.cleanup()

    def record(self, binders=BINDERS, claim=CLAIM):
        return wt.record_binders(self.ledger, claim, self.root, runner=goal_runner(binders))

    def assume(self, index, type_=None, change="add", text=None):
        data = {"text": text or f"assumption {index}", "standing": "hypothesis", "origin": "statement",
                "change": change}
        if index is not None:
            data["binder"] = {"index": index, "type": type_ if type_ is not None else BINDERS[index]["type"]}
        return self.ledger.append("assumption", CLAIM, data, CLI)

    def match_all(self):
        self.assume(0)
        self.assume(3)

    def status(self, env=None):
        return derive_status(self.ledger.read(), CLAIM, env or {})

    def axis(self, env=None):
        return self.status(env)["axes"]["assumptions"]

    def cli(self, *args):
        return subprocess.run([sys.executable, str(LAUNCHER), *args], capture_output=True, text=True,
                              env=os.environ.copy())


class RecordTests(Case):
    def test_binders_are_recorded_against_the_frozen_statement(self):
        event = self.record()
        self.assertEqual(event["kind"], "binders")
        self.assertEqual(event["actor"]["role"], "gate")
        self.assertEqual(event["data"]["statement"], self.artifact)
        self.assertEqual(event["data"]["binders"], BINDERS)
        self.assertEqual(event["data"]["tier"], "local")

    def test_a_claim_without_a_statement_is_refused(self):
        self.ledger.append("claim_created", "inv/u", {"text": "Other.", "kind": "theorem"}, CLI)
        with self.assertRaises(wt.NoStatement):
            self.record(claim="inv/u")
        self.assertEqual([e for e in self.ledger.read() if e["kind"] == "binders"], [])

    def test_an_environment_failure_records_nothing(self):
        with self.assertRaises(wt.WitnessError):
            wt.record_binders(self.ledger, CLAIM, self.root, runner=goal_runner(error="Lean could not run"))
        self.assertEqual([e for e in self.ledger.read() if e["kind"] == "binders"], [])

    def test_a_malformed_driver_report_records_nothing(self):
        for bad in ([{"name": "a", "type": "P", "binder": "explicit", "prop": "yes", "local_head": False}],
                    [{"name": "a", "type": "P", "binder": "weird", "prop": True, "local_head": False}],
                    [{"name": "a", "type": 3, "binder": "explicit", "prop": True, "local_head": False}],
                    [{"name": "a", "type": "P", "binder": "explicit", "prop": True}],
                    "not a list"):
            with self.subTest(bad=bad), self.assertRaises(wt.WitnessError):
                self.record(binders=bad)
        self.assertEqual([e for e in self.ledger.read() if e["kind"] == "binders"], [])

    def test_binders_cannot_be_added_by_hand(self):
        run = self.cli("event", "add", "--dir", str(self.ledger.directory), "--claim", CLAIM, "--kind", "binders",
                       "--data", json.dumps({"statement": self.artifact, "binders": BINDERS}))
        self.assertNotEqual(run.returncode, 0)

    def test_cli_without_a_lean_project_records_nothing(self):
        run = self.cli("binders", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                       "--project", str(self.root / "no-project"))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("nothing recorded", run.stderr)
        self.assertNotIn("Traceback", run.stderr)
        self.assertEqual([e for e in self.ledger.read() if e["kind"] == "binders"], [])

    def test_cli_for_a_claim_without_a_statement_fails_cleanly(self):
        self.ledger.append("claim_created", "inv/u", {"text": "Other.", "kind": "theorem"}, CLI)
        run = self.cli("binders", "--dir", str(self.ledger.directory), "--claim", "inv/u", "--project", str(self.root))
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn("statement", run.stderr)
        self.assertNotIn("Traceback", run.stderr)


class AxisTests(Case):
    def test_no_binders_recorded_is_unknown(self):
        self.match_all()
        self.assertEqual(self.axis()["state"], "unknown")

    def test_every_hypothesis_and_local_class_matched(self):
        self.record()
        self.match_all()
        axis = self.axis()
        self.assertEqual((axis["state"], axis["unmatched"], axis["citations"]), ("all-matched", [], []))

    def test_data_binders_and_library_classes_need_no_assumption(self):
        self.record()
        self.match_all()  # nothing for n or Fintype (Fin n)
        self.assertEqual(self.axis()["state"], "all-matched")

    def test_an_unmatched_local_class_is_a_citation(self):
        self.record()
        self.assume(3)
        axis = self.axis()
        self.assertEqual(axis["state"], "conditional")
        self.assertEqual(axis["citations"], ["Cited"])
        self.assertEqual([u["index"] for u in axis["unmatched"]], [0])

    def test_an_unmatched_hypothesis_is_listed_and_not_a_citation(self):
        self.record()
        self.assume(0)
        axis = self.axis()
        self.assertEqual(([u["index"] for u in axis["unmatched"]], axis["citations"]), ([3], []))
        self.assertEqual(axis["unmatched"][0]["type"], "1 ≤ n")

    def test_a_removed_assumption_no_longer_matches(self):
        self.record()
        self.match_all()
        self.assume(3, change="remove", text="assumption 3")
        self.assertEqual([u["index"] for u in self.axis()["unmatched"]], [3])

    def test_an_assumption_naming_another_type_does_not_match(self):
        self.record()
        self.assume(0)
        self.assume(3, type_="2 ≤ n")
        self.assertEqual([u["index"] for u in self.axis()["unmatched"]], [3])

    def test_an_assumption_with_no_binder_field_does_not_match(self):
        self.record()
        self.assume(0)
        self.assume(None, text="n is at least one")
        self.assertEqual(self.axis()["state"], "unmatched")

    def test_malformed_binder_fields_on_assumptions_are_ignored_not_fatal(self):
        self.record()
        self.assume(0)
        for binder in ({"index": "3", "type": "1 ≤ n"}, {"index": True, "type": "1 ≤ n"}, {"index": 3},
                       [3, "1 ≤ n"], {"index": 99, "type": "1 ≤ n"}):
            self.ledger.append("assumption", CLAIM, {"text": f"bad {binder}", "standing": "h", "origin": "o",
                                                     "change": "add", "binder": binder}, CLI)
        self.assertEqual([u["index"] for u in self.axis()["unmatched"]], [3])

    def test_binders_of_another_statement_are_ignored(self):
        self.ledger.append("binders", CLAIM, {"statement": "0" * 64, "binders": BINDERS, "tier": "local"}, GATE)
        self.match_all()
        self.assertEqual(self.axis()["state"], "unknown")

    def test_malformed_binders_events_are_ignored_not_fatal(self):
        with self.assertRaises(ValueError):  # the ledger itself refuses a binders field that is not a list
            self.ledger.append("binders", CLAIM, {"statement": self.artifact, "binders": "x", "tier": "local"}, GATE)
        for binders in ([{"name": "a"}], [{"name": "a", "type": "P", "binder": "explicit", "prop": 1,
                                          "local_head": False}]):
            self.ledger.append("binders", CLAIM, {"statement": self.artifact, "binders": binders, "tier": "local"}, GATE)
        self.assertEqual(self.axis()["state"], "unknown")

    def test_the_first_well_formed_record_stands(self):
        self.record()
        self.record(binders=BINDERS[:2])  # a later record cannot drop a hypothesis
        self.assume(0)
        self.assertEqual([u["index"] for u in self.axis()["unmatched"]], [3])


class GateCase(Case):
    """A fully signed, judged claim; each test removes or changes one thing."""

    def setUp(self):
        super().setUp()
        self.signed = [self.sign(self.statement, "statement")]
        waiver = self.ledger.append("waiver", CLAIM, {"what": "assumption audit", "reason": "audited elsewhere",
                                                      "signature": "s"}, CLI)
        self.signed.append(self.sign(waiver, "waiver"))

    def sign(self, event, judgment):
        return {"claim": CLAIM, "target_seq": event["seq"], "judgment": judgment,
                "target_event": Ledger.event_hash(event)}

    def check(self, polarity="claim"):
        decl = "t" if polarity == "claim" else "t_negation"
        return self.ledger.append("check", CLAIM, {"artifact": PROOF, "target_decl": decl, "polarity": polarity,
                                                   "result": "pass", "report_hash": "b" * 64, "pins": {},
                                                   "tier": "local"}, GATE)

    def fidelity(self, cls="faithful", direction="F=>I", scope=None):
        data = {"statement_hash": PROOF, "class": cls, "direction": direction, "judge": "signed-human", "rows": []}
        if scope:
            data["scope_note"] = scope
        event = self.ledger.append("fidelity", CLAIM, data, CLI)
        self.signed.append(self.sign(event, "fidelity"))

    def witness(self, mode="satisfiable"):
        self.ledger.append("witness", CLAIM, {"goal": "g", "artifact": "a" * 64, "statement": self.artifact,
                                              "mode": mode, "decl": f"t_{mode}", "result": "pass", "problem": None,
                                              "axioms": [], "tier": "local"}, GATE)

    def env(self, check):
        d = check["data"]
        return {"judged": [{"claim": CLAIM, "seq": check["seq"], "artifact": d["artifact"],
                            "target_decl": d["target_decl"], "polarity": d["polarity"],
                            "challenge_hash": self.statement["data"]["challenge_hash"], "result": "pass"}],
                "signed": self.signed}

    def proof(self, cls="faithful", scope=None, witness=True, binders=True):
        check = self.check()
        self.fidelity(cls, scope=scope)
        if witness:
            self.witness()
        if binders:
            self.record()
        return self.env(check)

    def stubbed(self, env):
        with patch("mathproof_core.status._NOT_YET", ()):
            return self.status(env)


class ProofGateTests(GateCase):
    def test_no_binders_recorded_misses_binder_enumeration(self):
        env = self.proof(binders=False)
        self.match_all()
        status = self.stubbed(env)
        self.assertIn("binder enumeration", status["missing"])
        self.assertEqual(status["headline"], "judged-unreviewed")

    def test_all_matched_with_every_gate_met_is_established(self):
        env = self.proof()
        self.match_all()
        status = self.stubbed(env)
        self.assertEqual((status["headline"], status["verdict"], status["lean_status"]),
                         ("established", "VALID", "LEAN-CHECKED"))

    def test_partial_fidelity_is_established_partial_with_its_scope(self):
        env = self.proof(cls="partial", scope="n at most 10")
        self.match_all()
        status = self.stubbed(env)
        self.assertEqual(status["headline"], "established(partial)")
        self.assertEqual(status["verdict"], "VALID (n at most 10)")

    def test_an_unmatched_cited_class_gives_conditional_naming_the_citation(self):
        env = self.proof()
        self.assume(3)
        status = self.stubbed(env)
        self.assertEqual(status["headline"], "conditional")
        self.assertEqual(status["verdict"], "CONDITIONALLY VALID (Cited)")

    def test_an_unmatched_hypothesis_misses_the_match(self):
        env = self.proof()
        self.assume(0)
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "unmatched")
        self.assertIn("assumption match", status["missing"])
        self.assertEqual((status["headline"], status["verdict"]), ("judged-unreviewed", "UNVERIFIED"))

    def test_a_citation_is_not_named_while_a_hypothesis_is_also_unmatched(self):
        env = self.proof()
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["citations"], ["Cited"])
        self.assertIn("assumption match", status["missing"])
        self.assertEqual((status["headline"], status["verdict"]), ("judged-unreviewed", "UNVERIFIED"))

    def test_the_challenge_and_dependency_gates_still_block_everything(self):
        env = self.proof()
        self.match_all()
        status = self.status(env)
        self.assertEqual(status["headline"], "judged-unreviewed")
        self.assertEqual(status["missing"], ["challenge", "dependency check"])
        self.assertFalse(status["verdict"].startswith(("VALID", "CONDITIONALLY")))

    def test_no_witness_is_not_established(self):
        env = self.proof(witness=False)
        self.match_all()
        status = self.stubbed(env)
        self.assertEqual(status["headline"], "judged-unreviewed")
        self.assertIn("vacuity witness", status["missing"])

    def test_vacuous_hypotheses_block_established_and_conditional(self):
        env = self.proof()
        self.witness("vacuous")
        for extra in ((), (0,)):
            with self.subTest(matched_only=extra):
                self.assume(3)
                for index in extra:
                    self.assume(index)
                status = self.stubbed(env)
                self.assertNotIn(status["headline"], ("established", "established(partial)", "conditional"))
                self.assertFalse(status["verdict"].startswith(("VALID", "CONDITIONALLY")))

    def test_a_refutation_candidate_blocks_established(self):
        env = self.proof()
        self.match_all()
        self.ledger.append("certificate", CLAIM, {"certificate": {"witness": {"n": 1}, "method": "exact-rational",
                                                                  "hypothesis_checks": [], "conclusion_check": {}}},
                           GATE)
        status = self.stubbed(env)
        self.assertNotEqual(status["headline"], "established")
        self.assertFalse(status["verdict"].startswith("VALID"))

    def test_instance_fidelity_cannot_establish_a_proof(self):
        check = self.check()
        self.fidelity("instance")
        self.witness()
        self.record()
        self.match_all()
        status = self.stubbed(self.env(check))
        self.assertNotIn(status["headline"], ("established", "established(partial)", "conditional"))

    def test_unsigned_fidelity_is_not_established(self):
        check = self.check()
        self.ledger.append("fidelity", CLAIM, {"statement_hash": PROOF, "class": "faithful", "direction": "F=>I",
                                               "judge": "signed-human", "rows": []}, CLI)
        self.witness()
        self.record()
        self.match_all()
        status = self.stubbed(self.env(check))
        self.assertEqual(status["headline"], "judged-unreviewed")

    def test_without_the_judge_a_local_pass_stays_local(self):
        self.proof()
        self.match_all()
        status = self.stubbed({"signed": self.signed})
        self.assertEqual(status["headline"], "kernel-passed-local")


class RefutationGateTests(GateCase):
    def refutation(self):
        check = self.check("negation")
        self.fidelity(direction="I=>F")
        return self.env(check)

    def test_a_refutation_needs_binders_recorded(self):
        env = self.refutation()
        self.assertIn("binder enumeration", self.stubbed(env)["missing"])

    def test_a_refutation_with_an_unmatched_binder_misses_the_match(self):
        env = self.refutation()
        self.record()
        self.assume(0)
        status = self.stubbed(env)
        self.assertIn("assumption match", status["missing"])
        self.assertEqual(status["headline"], "judged-unreviewed")

    def test_a_refutation_with_all_binders_matched_is_certified(self):
        env = self.refutation()
        self.record()
        self.match_all()
        status = self.stubbed(env)
        self.assertEqual((status["headline"], status["verdict"]), ("refuted-certified", "INVALID"))


class ReportTests(Case):
    def test_report_lists_unmatched_binders(self):
        self.record()
        self.assume(3)
        report = render_report(self.ledger, CLAIM)
        self.assertIn("Assumptions", report)
        self.assertIn("unmatched", report)
        self.assertIn("Cited", report)


if __name__ == "__main__":
    unittest.main()
