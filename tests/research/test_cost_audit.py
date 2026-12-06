"""S2.4.T1.3: the assumption cost audit (REQ-015), which makes the assumption-audit gate live.

An `audit` event names an assumption by its text and judges it on seven cost axes: consistency,
non-circularity, scope, strength, reachability, downstream-fit, and quantitative-cost. Each axis is
`{"result": "pass" | "fail" | "not-applicable", "note": str}`; the ledger refuses an audit with an
axis missing, an extra axis, or another result. An audit passes when no axis fails and consistency
and non-circularity both pass.

A person signs an audit (`audit` is signable). An audit counts only if it is signed, names an active
assumption's text, and comes after that assumption's latest event. The latest counting audit of an
assumption decides it.

Every active assumption that matches a required binder needs a counting audit, or else the judged
claim misses "assumption audit". A signed waiver `{"what": "assumption audit"}` stands in for audits
of given assumptions, never of a `standing: "proposed"` one (an added assumption, REQ-014). A
counting audit that does not pass makes the axis `audit-failed` and blocks "assumption fails cost
audit".

The assumptions axis (contract IF-claim-status-v2): `unknown`, `unmatched` (a hypothesis with no
assumption), `audit-failed`, `conditional` (a citation unmatched, or a proposed assumption matched),
`all-matched`. A proof is `established` when all-matched and `conditional` when conditional,
naming the citations, or else with LEAN-CHECKED (partial: <the proposed assumptions>). A refutation
needs all-matched, or it misses "assumption match".

The challenge and the dependency check (S2.5.T2) are not built, so `_NOT_YET` now lists them, and
nothing reaches VALID or INVALID yet. Headline tests stub `_NOT_YET` as GateCase does.
"""

import unittest

import _paths  # noqa: F401  (puts skill/scripts on the path)

from mathproof_core import signature, status as status_module
from mathproof_core.report import render_report
from test_assumption_match import CLAIM, CLI, GateCase

AXES = ("consistency", "non-circularity", "scope", "strength", "reachability", "downstream-fit",
        "quantitative-cost")


def axes(fail=(), not_applicable=()):
    return {axis: {"result": "fail" if axis in fail else "not-applicable" if axis in not_applicable else "pass",
                   "note": "checked"} for axis in AXES}


class AuditCase(GateCase):
    def given(self, index, text=None, standing="hypothesis", change="add"):
        data = {"text": text or f"assumption {index}", "standing": standing, "origin": "statement", "change": change,
                "binder": {"index": index, "type": ["Cited", "ℕ", "Fintype (Fin n)", "1 ≤ n"][index]}}
        return self.ledger.append("assumption", CLAIM, data, CLI)

    def audit(self, text, sign=True, **kw):
        event = self.ledger.append("audit", CLAIM, {"assumption": text, "cost_axes": axes(**kw)}, CLI)
        if sign:
            self.signed.append(self.sign(event, "audit"))
        return event

    def unwaived(self):
        """Drop the waiver GateCase signs, so only audits count."""
        self.signed = [s for s in self.signed if s["judgment"] != "waiver"]

    def audited_proof(self):
        env = self.proof()
        self.unwaived()
        self.match_all()
        self.audit("assumption 0")
        self.audit("assumption 3")
        return env

    def stubbed(self, env):
        env = dict(env, signed=self.signed)
        return super().stubbed(env)


class RecordTests(AuditCase):
    def test_a_well_formed_audit_is_recorded(self):
        self.assertEqual(self.audit("assumption 0")["kind"], "audit")

    def test_the_ledger_refuses_a_malformed_audit(self):
        good = axes()
        for cost_axes in ({}, {k: v for k, v in good.items() if k != "scope"}, {**good, "beauty": good["scope"]},
                          {**good, "scope": {"result": "maybe", "note": ""}}, {**good, "scope": "pass"},
                          {**good, "scope": {"note": "no result"}}, "pass"):
            with self.subTest(cost_axes=cost_axes), self.assertRaises(ValueError):
                self.ledger.append("audit", CLAIM, {"assumption": "assumption 0", "cost_axes": cost_axes}, CLI)

    def test_an_audit_is_signable(self):
        self.assertEqual(signature.SIGNABLE["audit"], "audit")

    def test_derivation_version(self):
        self.assertEqual(status_module.DERIVATION_VERSION, "m1-5")

    def test_only_unbuilt_gates_remain_not_yet(self):
        self.assertEqual(status_module._NOT_YET, ("challenge", "dependency check"))


class GateTests(AuditCase):
    def test_matched_assumptions_without_audits_miss_the_audit(self):
        env = self.proof()
        self.unwaived()
        self.match_all()
        status = self.stubbed(env)
        self.assertIn("assumption audit", status["missing"])
        self.assertEqual(status["headline"], "judged-unreviewed")

    def test_signed_passing_audits_give_established(self):
        status = self.stubbed(self.audited_proof())
        self.assertEqual(status["axes"]["assumptions"]["state"], "all-matched")
        self.assertEqual((status["headline"], status["verdict"], status["lean_status"]),
                         ("established", "VALID", "LEAN-CHECKED"))

    def test_an_unsigned_audit_does_not_count(self):
        env = self.proof()
        self.unwaived()
        self.match_all()
        self.audit("assumption 0")
        self.audit("assumption 3", sign=False)
        self.assertIn("assumption audit", self.stubbed(env)["missing"])

    def test_an_audit_before_the_assumption_changed_does_not_count(self):
        env = self.audited_proof()
        self.given(3, text="assumption 3", change="strengthen")
        self.assertIn("assumption audit", self.stubbed(env)["missing"])

    def test_an_audit_of_another_text_does_not_count(self):
        env = self.proof()
        self.unwaived()
        self.match_all()
        self.audit("assumption 0")
        self.audit("n is at least one")
        self.assertIn("assumption audit", self.stubbed(env)["missing"])

    def test_a_failing_axis_is_audit_failed_and_blocks(self):
        env = self.audited_proof()
        self.audit("assumption 3", fail=("strength",))
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "audit-failed")
        self.assertIn("assumption fails cost audit", status["blocked"])
        self.assertNotIn(status["headline"], ("established", "established(partial)", "conditional"))
        self.assertFalse(status["verdict"].startswith(("VALID", "CONDITIONALLY")))

    def test_consistency_and_non_circularity_must_pass_not_be_skipped(self):
        for axis in ("consistency", "non-circularity"):
            with self.subTest(axis=axis):
                env = self.audited_proof()
                self.audit("assumption 3", not_applicable=(axis,))
                self.assertEqual(self.stubbed(env)["axes"]["assumptions"]["state"], "audit-failed")

    def test_other_axes_may_be_not_applicable(self):
        env = self.audited_proof()
        self.audit("assumption 3", not_applicable=("downstream-fit", "quantitative-cost"))
        self.assertEqual(self.stubbed(env)["headline"], "established")

    def test_the_latest_signed_audit_decides(self):
        env = self.audited_proof()
        self.audit("assumption 3", fail=("consistency",))
        self.audit("assumption 3")
        self.assertEqual(self.stubbed(env)["headline"], "established")
        self.audit("assumption 3", fail=("consistency",))
        self.assertEqual(self.stubbed(env)["axes"]["assumptions"]["state"], "audit-failed")

    def test_an_unsigned_failing_audit_changes_nothing(self):
        env = self.audited_proof()
        self.audit("assumption 3", fail=("consistency",), sign=False)
        self.assertEqual(self.stubbed(env)["headline"], "established")

    def test_a_signed_waiver_covers_given_assumptions(self):
        env = self.proof()
        self.match_all()
        status = self.stubbed(env)
        self.assertNotIn("assumption audit", status["missing"])
        self.assertEqual(status["headline"], "established")

    def test_an_unsigned_waiver_changes_nothing(self):
        env = self.proof()
        self.unwaived()
        self.match_all()
        status = self.stubbed(env)
        self.assertIn("assumption audit", status["missing"])
        self.assertIn("an unsigned assumption audit waiver changes nothing", status["warnings"])

    def test_a_waiver_does_not_cover_a_proposed_assumption(self):
        env = self.proof()
        self.given(0)
        self.given(3, text="n is at least one", standing="proposed")
        status = self.stubbed(env)
        self.assertIn("assumption audit", status["missing"])
        self.assertNotEqual(status["headline"], "conditional")

    def test_challenge_and_dependency_check_are_still_missing(self):
        status = self.status(dict(self.audited_proof(), signed=self.signed))
        self.assertEqual(status["missing"], ["challenge", "dependency check"])
        self.assertEqual((status["headline"], status["verdict"]), ("judged-unreviewed", "UNVERIFIED"))


class ConditionalTests(AuditCase):
    def test_a_proposed_assumption_with_a_passing_audit_is_conditional_and_named(self):
        env = self.proof()
        self.unwaived()
        self.given(0)
        self.given(3, text="n is at least one", standing="proposed")
        self.audit("assumption 0")
        self.audit("n is at least one")
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "conditional")
        self.assertEqual((status["headline"], status["verdict"]), ("conditional", "CONDITIONALLY VALID"))
        self.assertEqual(status["lean_status"], "LEAN-CHECKED (partial: n is at least one)")

    def test_a_proposed_assumption_failing_its_audit_earns_no_conditional(self):
        env = self.proof()
        self.given(0)
        self.given(3, text="n is at least one", standing="proposed")
        self.audit("n is at least one", fail=("non-circularity",))
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "audit-failed")
        self.assertNotEqual(status["headline"], "conditional")
        self.assertFalse(status["verdict"].startswith("CONDITIONALLY"))

    def test_an_unmatched_citation_is_conditional_naming_it(self):
        env = self.proof()
        self.given(3)
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "conditional")
        self.assertEqual((status["headline"], status["verdict"]), ("conditional", "CONDITIONALLY VALID (Cited)"))

    def test_a_citation_and_a_proposed_assumption_are_both_named(self):
        env = self.proof()
        self.given(3, text="n is at least one", standing="proposed")
        self.audit("n is at least one")
        status = self.stubbed(env)
        self.assertEqual(status["verdict"], "CONDITIONALLY VALID (Cited, n is at least one)")

    def test_a_conditional_partial_proof_keeps_its_fidelity_scope(self):
        env = self.proof(cls="partial", scope="n at most 10")
        self.given(0)
        self.given(3, text="n is at least one", standing="proposed")
        self.audit("n is at least one")
        status = self.stubbed(env)
        self.assertEqual((status["headline"], status["lean_status"]),
                         ("conditional", "LEAN-CHECKED (partial: n is at least one; within n at most 10)"))

    def test_an_unmatched_hypothesis_is_not_conditional(self):
        env = self.proof()
        self.given(0)
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["state"], "unmatched")
        self.assertIn("assumption match", status["missing"])
        self.assertEqual(status["headline"], "judged-unreviewed")


class RefutationTests(AuditCase):
    def refutation(self):
        check = self.check("negation")
        self.fidelity(direction="I=>F")
        self.record()
        return self.env(check)

    def test_all_matched_and_audited_is_refuted_certified(self):
        env = self.refutation()
        self.unwaived()
        self.match_all()
        self.audit("assumption 0")
        self.audit("assumption 3")
        self.assertEqual(self.stubbed(env)["headline"], "refuted-certified")

    def test_a_refutation_needs_the_audit(self):
        env = self.refutation()
        self.unwaived()
        self.match_all()
        self.assertIn("assumption audit", self.stubbed(env)["missing"])

    def test_a_refutation_with_an_unmatched_citation_misses_the_match(self):
        env = self.refutation()
        self.given(3)
        status = self.stubbed(env)
        self.assertIn("assumption match", status["missing"])
        self.assertNotEqual(status["headline"], "refuted-certified")

    def test_a_refutation_with_a_proposed_assumption_misses_the_match(self):
        env = self.refutation()
        self.given(3)
        self.given(0, text="cited", standing="proposed")
        self.audit("cited")
        status = self.stubbed(env)
        self.assertEqual(status["axes"]["assumptions"]["proposed"], ["cited"])
        self.assertIn("assumption match", status["missing"])
        self.assertNotEqual(status["headline"], "refuted-certified")


class VacuityTests(AuditCase):
    def test_example_7_a_vacuous_repair_cannot_pass_consistency(self):
        """linear-004: "assume A invertible" with A * A = 0 is vacuous. A signed audit saying the repair is
        consistent is contradicted by the passing vacuity proof: the claim stays blocked, with a warning."""
        env = self.audited_proof()
        self.witness("vacuous")
        status = self.stubbed(env)
        self.assertIn("vacuous hypotheses", status["blocked"])
        self.assertTrue(any("consistency" in w for w in status["warnings"]), status["warnings"])
        self.assertFalse(status["verdict"].startswith(("VALID", "CONDITIONALLY")))


class ReportTests(AuditCase):
    def test_report_shows_a_failed_audit(self):
        self.record()
        self.match_all()
        self.audit("assumption 3", fail=("scope",))
        report = render_report(self.ledger, CLAIM, {"signed": self.signed})
        self.assertIn("audit-failed", report)
        self.assertIn("assumption 3", report)


if __name__ == "__main__":
    unittest.main()
