"""S3.2.T2: exact certificates and the refutation path (REQ-063, IF-cert-v0).

`certify` is a gate: it re-runs every check of a certificate at the witness before recording it.
A certificate file is JSON:

    {"witness": {...}, "hypothesis_checks": [{"hypothesis": TEXT, "method": M, "check": PATH | "step": SEQ,
     "universal": bool}], "conclusion_check": {"method": M, "check": PATH}, "trace": {...} (optional)}

M is `exact-rational`, `interval`, or (hypotheses only) `lean`. A check script speaks the triage
protocol (test_triage.py) in mode `exact` or `interval`: a hypothesis must hold at the witness (exact
margin > 0, or interval lo > 0) and the conclusion must fail there (exact margin <= 0, or interval
hi <= 0). Every active assumption of the claim must be addressed, and nothing else; a universal
hypothesis must cite a passing `step` check of the claim (method `lean`). A rejected certificate
records nothing.

A recorded certificate gives `refutation-candidate`, with its method, and blocks VALID; it never
gives INVALID. `refuted-certified` (INVALID) needs an authoritative judged pass of the negation, a
signed statement, and a signed fidelity judgment that is not `unfaithful`. A budget stop still reads
`unresolved`.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from _paths import ROOT
from mathproof_core import certify, status as status_module
from mathproof_core.events import COST_AXES
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"
CLI = {"context_id": "t", "role": "cli", "kind": "self-declared"}
GATE = {"context_id": "t", "role": "gate", "kind": "runner"}
CLAIM = "inv/c"


def exact(expression):
    """A check script whose exact margin at the witness is `expression` in the witness's n."""
    return ("import json, sys\nfrom fractions import Fraction\nr = json.load(sys.stdin)\n"
            "if r['mode'] != 'exact':\n    print(json.dumps({'unsupported': True})); sys.exit()\n"
            "n = Fraction(r['violation']['n'])\n"
            f"print(json.dumps({{'margin': str({expression})}}))\n")


def interval(lo, hi):
    return ("import json, sys\nr = json.load(sys.stdin)\n"
            "if r['mode'] != 'interval':\n    print(json.dumps({'unsupported': True})); sys.exit()\n"
            f"print(json.dumps({{'lo': '{lo}', 'hi': '{hi}'}}))\n")


FLOAT_LEAK = "import json, sys\njson.load(sys.stdin)\nprint(json.dumps({'margin': 0.5}))\n"


class CertCase(unittest.TestCase):
    """Claim: for every integer n >= 1 with n odd, n^2 < 2^n. False at n = 3 (9 > 8)."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ledger = Ledger.init(self.root / "inv")
        self.ledger.append("claim_created", CLAIM, {"text": "n >= 1 and n odd imply n^2 < 2^n.", "kind": "theorem"}, CLI)
        for text in ("n >= 1", "n is odd"):
            self.assertumption(text)

    def assertumption(self, text, change="add"):
        self.ledger.append("assumption", CLAIM, {"text": text, "standing": "given", "origin": "statement",
                                                "change": change}, CLI)

    def script(self, text):
        path = self.root / f"s{len(list(self.root.glob('s*.py')))}.py"
        path.write_text(text, encoding="utf-8")
        return str(path)

    def cert(self, n=3, hypotheses=None, conclusion=None, **extra):
        if hypotheses is None:
            hypotheses = [{"hypothesis": "n >= 1", "method": "exact-rational", "check": self.script(exact("n - 1 + 1"))},
                          {"hypothesis": "n is odd", "method": "exact-rational",
                           "check": self.script(exact("1 if n % 2 == 1 else -1"))}]
        conclusion = conclusion or {"method": "exact-rational", "check": self.script(exact("2 ** n - n * n"))}
        body = {"witness": {"n": n}, "hypothesis_checks": hypotheses, "conclusion_check": conclusion, **extra}
        path = self.root / "cert.json"
        path.write_text(json.dumps(body), encoding="utf-8")
        return path

    def certificates(self):
        return [e for e in self.ledger.read() if e["kind"] == "certificate"]

    def rejected(self, path):
        with self.assertRaises(certify.CertError):
            certify.certify(self.ledger, CLAIM, path)
        self.assertEqual(self.certificates(), [])

    def status(self, env=None):
        return derive_status(self.ledger.read(), CLAIM, env or {})


class GateTests(CertCase):
    def test_exact_certificate_is_recorded_with_its_scripts(self):
        certify.certify(self.ledger, CLAIM, self.cert())
        [event] = self.certificates()
        self.assertEqual(event["actor"]["kind"], "runner")
        body = event["data"]["certificate"]
        self.assertEqual((body["witness"], body["method"]), ({"n": 3}, "exact-rational"))
        for check in body["hypothesis_checks"] + [body["conclusion_check"]]:
            self.ledger.get_artifact(check["artifact"])  # stored, by hash

    def test_witness_missing_one_hypothesis_is_rejected(self):
        hypotheses = [{"hypothesis": "n >= 1", "method": "exact-rational", "check": self.script(exact("n"))}]
        self.rejected(self.cert(hypotheses=hypotheses))

    def test_unknown_hypothesis_is_rejected(self):
        hypotheses = [{"hypothesis": "n >= 1", "method": "exact-rational", "check": self.script(exact("n"))},
                      {"hypothesis": "n is odd", "method": "exact-rational", "check": self.script(exact("1"))},
                      {"hypothesis": "n is prime", "method": "exact-rational", "check": self.script(exact("1"))}]
        self.rejected(self.cert(hypotheses=hypotheses))

    def test_removed_assumption_need_not_be_addressed(self):
        self.assertumption("n is odd", change="remove")
        hypotheses = [{"hypothesis": "n >= 1", "method": "exact-rational", "check": self.script(exact("n"))}]
        certify.certify(self.ledger, CLAIM, self.cert(n=4, hypotheses=hypotheses))
        self.assertEqual(len(self.certificates()), 1)

    def test_hypothesis_false_at_the_witness_is_rejected(self):
        self.rejected(self.cert(n=4))  # 4 is not odd

    def test_conclusion_true_at_the_witness_is_rejected(self):
        self.rejected(self.cert(n=5))  # 25 < 32 holds

    def test_universal_hypothesis_needs_lean(self):
        hypotheses = [{"hypothesis": "n >= 1", "method": "exact-rational", "check": self.script(exact("n")),
                       "universal": True},
                      {"hypothesis": "n is odd", "method": "exact-rational", "check": self.script(exact("1"))}]
        self.rejected(self.cert(hypotheses=hypotheses))

    def test_universal_hypothesis_with_a_passing_step_check(self):
        step = self.ledger.append("check", CLAIM, {"artifact": "a" * 64, "target_decl": "h1", "polarity": "step",
                                                   "result": "pass", "report_hash": "b" * 64, "pins": {}, "tier": "local"},
                                  GATE)
        hypotheses = [{"hypothesis": "n >= 1", "method": "lean", "step": step["seq"], "universal": True},
                      {"hypothesis": "n is odd", "method": "exact-rational", "check": self.script(exact("1"))}]
        certify.certify(self.ledger, CLAIM, self.cert(hypotheses=hypotheses))
        body = self.certificates()[0]["data"]["certificate"]
        self.assertEqual(body["hypothesis_checks"][0]["step"], step["seq"])

    def test_lean_hypothesis_needs_a_passing_step_check_of_this_claim(self):
        failed = self.ledger.append("check", CLAIM, {"artifact": "a" * 64, "target_decl": "h1", "polarity": "step",
                                                     "result": "fail", "report_hash": "b" * 64, "pins": {},
                                                     "tier": "local"}, GATE)
        not_a_step = self.ledger.append("check", CLAIM, {"artifact": "a" * 64, "target_decl": "main_theorem",
                                                         "polarity": "claim", "result": "pass", "report_hash": "b" * 64,
                                                         "pins": {}, "tier": "local"}, GATE)
        for seq in (failed["seq"], not_a_step["seq"], 999, 0):
            hypotheses = [{"hypothesis": "n >= 1", "method": "lean", "step": seq, "universal": True},
                          {"hypothesis": "n is odd", "method": "exact-rational", "check": self.script(exact("1"))}]
            with self.subTest(seq=seq):
                self.rejected(self.cert(hypotheses=hypotheses))

    def test_float_where_exact_is_required_is_rejected(self):
        self.rejected(self.cert(conclusion={"method": "exact-rational", "check": self.script(FLOAT_LEAK)}))

    def test_interval_method(self):
        conclusion = {"method": "interval", "check": self.script(interval("-2", "-1/2"))}
        certify.certify(self.ledger, CLAIM, self.cert(conclusion=conclusion))
        self.assertEqual(self.certificates()[0]["data"]["certificate"]["method"], "interval")

    def test_interval_that_does_not_decide_is_rejected(self):
        self.rejected(self.cert(conclusion={"method": "interval", "check": self.script(interval("-1", "1"))}))

    def test_search_trace_is_kept(self):
        trace = {"parent": "n=1", "mutation": "n+2", "violation_metric": "n^2 - 2^n", "feedback_used": "none",
                 "target_reached": True}
        certify.certify(self.ledger, CLAIM, self.cert(trace=trace))
        self.assertEqual(self.certificates()[0]["data"]["certificate"]["trace"], trace)

    def test_unknown_claim_and_bad_files_are_rejected(self):
        with self.assertRaises(certify.CertError):
            certify.certify(self.ledger, "inv/nope", self.cert())
        bad = self.root / "bad.json"
        bad.write_text("{", encoding="utf-8")
        self.rejected(bad)

    def test_cli(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "certify", "--dir", str(self.ledger.directory),
                              "--claim", CLAIM, str(self.cert())], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        bad = subprocess.run([sys.executable, str(LAUNCHER), "certify", "--dir", str(self.ledger.directory),
                              "--claim", CLAIM, str(self.cert(n=4))], capture_output=True, text=True)
        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
        self.assertNotIn("Traceback", bad.stderr)
        self.assertEqual(len(self.certificates()), 1)

    def test_certificate_cannot_be_added_by_hand(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "event", "add", "--dir", str(self.ledger.directory),
                              "--claim", CLAIM, "--kind", "certificate", "--data", json.dumps({"certificate": {}})],
                             capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)


class StatusCase(CertCase):
    def pass_check(self, polarity):
        decl = "main_theorem_negation" if polarity == "negation" else "main_theorem"
        return self.ledger.append("check", CLAIM, {"artifact": "f" * 64, "target_decl": decl, "polarity": polarity,
                                                   "result": "pass", "report_hash": "b" * 64, "pins": {},
                                                   "tier": "local"}, GATE)

    @staticmethod
    def judged(check, result="pass"):
        d = check["data"]
        return {"claim": CLAIM, "seq": check["seq"], "artifact": d["artifact"], "target_decl": d["target_decl"],
                "polarity": d["polarity"], "challenge_hash": "c" * 64, "result": result}


class CandidateStatusTests(StatusCase):
    def test_exact_witness_alone_gives_refutation_candidate(self):
        certify.certify(self.ledger, CLAIM, self.cert())
        status = self.status()
        self.assertEqual(status["headline"], "refutation-candidate")
        self.assertEqual(status["verdict"], "UNVERIFIED")
        self.assertIn("exact-rational", status["lean_status"])

    def test_candidate_blocks_valid(self):
        check = self.pass_check("claim")
        certify.certify(self.ledger, CLAIM, self.cert())
        status = self.status({"judged": [self.judged(check)]})
        self.assertIn("refutation candidate", status["blocked"])
        self.assertFalse(status["verdict"].startswith("VALID"))

    def test_budget_stop_with_a_candidate_is_unresolved(self):
        certify.certify(self.ledger, CLAIM, self.cert())
        self.ledger.append("budget_stop", CLAIM, {"reason": "out of attempts", "open_items": ["x"]}, CLI)
        self.assertEqual(self.status()["headline"], "unresolved")

class RefutedCertifiedTests(StatusCase):
    """Only an authoritative refutation with every gate met is INVALID.

    These tests stub the unbuilt challenge and dependency gates by emptying `status._NOT_YET`.
    A signed waiver covers the given assumption's audit unless a test removes it or records a failure.
    """

    def setUp(self):
        super().setUp()
        patcher = patch("mathproof_core.status._NOT_YET", ())
        patcher.start()
        self.addCleanup(patcher.stop)
        self.statement = self.ledger.append("statement_frozen", CLAIM, {"artifact": "e" * 64}, CLI)
        self.ledger.append("binders", CLAIM, {"statement": "e" * 64, "binders": [
            {"name": "h", "type": "1 ≤ n", "binder": "explicit", "prop": True, "local_head": False}]}, GATE)
        self.ledger.append("assumption", CLAIM, {"text": "n >= 1", "standing": "given", "origin": "statement",
                                                "change": "add", "binder": {"index": 0, "type": "1 ≤ n"}}, CLI)
        self.waiver = self.ledger.append("waiver", CLAIM, {"what": "assumption audit", "reason": "audited elsewhere",
                                                          "signature": "s"}, CLI)
        self.negation = self.pass_check("negation")

    def fidelity(self, cls="faithful", scope=None):
        data = {"statement_hash": "f" * 64, "class": cls, "direction": "I=>F", "judge": "signed-human", "rows": []}
        if scope:
            data["scope_note"] = scope
        return self.ledger.append("fidelity", CLAIM, data, CLI)

    def signed(self, *events):
        kinds = {"statement_frozen": "statement", "fidelity": "fidelity", "waiver": "waiver", "audit": "audit"}
        return [{"claim": CLAIM, "target_seq": e["seq"], "judgment": kinds[e["kind"]],
                 "target_event": Ledger.event_hash(e)} for e in events]

    def env(self, *signed, result="pass"):
        return {"judged": [self.judged(self.negation, result)], "signed": self.signed(self.waiver, *signed)}

    def test_authoritative_refutation_with_both_signatures(self):
        fidelity = self.fidelity()
        status = self.status(self.env(self.statement, fidelity))
        self.assertEqual((status["headline"], status["verdict"], status["lean_status"]),
                         ("refuted-certified", "INVALID", "LEAN-CHECKED"))

    def test_assumption_audit_is_still_required(self):
        fidelity = self.fidelity()
        env = self.env(self.statement, fidelity)
        env["signed"] = self.signed(self.statement, fidelity)
        status = self.status(env)
        self.assertEqual((status["headline"], status["missing"]), ("judged-unreviewed", ["assumption audit"]))
        self.assertEqual(status_module._NOT_YET, ())

    def test_a_failing_cost_audit_blocks_refutation_even_with_a_waiver(self):
        axes = {axis: {"result": "fail" if axis == "strength" else "pass"} for axis in COST_AXES}
        audit = self.ledger.append("audit", CLAIM, {"assumption": "n >= 1", "cost_axes": axes}, CLI)
        status = self.status(self.env(self.statement, self.fidelity(), audit))
        self.assertEqual(status["axes"]["assumptions"]["state"], "audit-failed")
        self.assertEqual(status["missing"], [])
        self.assertIn("assumption fails cost audit", status["blocked"])
        self.assertEqual((status["headline"], status["verdict"]), ("judged-unreviewed", "UNVERIFIED"))

    def test_local_refutation_is_not_certified(self):
        fidelity = self.fidelity()
        certify.certify(self.ledger, CLAIM, self.cert())
        status = self.status({"signed": self.signed(self.statement, fidelity)})
        self.assertNotEqual(status["headline"], "refuted-certified")
        self.assertFalse(status["verdict"].startswith("INVALID"))

    def test_exact_certificate_does_not_replace_the_judge(self):
        certify.certify(self.ledger, CLAIM, self.cert())
        fidelity = self.fidelity()
        status = self.status({"judged": [], "signed": self.signed(self.statement, fidelity)})
        self.assertNotEqual(status["headline"], "refuted-certified")

    def test_missing_fidelity_signature(self):
        self.fidelity()
        status = self.status(self.env(self.statement))
        self.assertEqual(status["headline"], "judged-unreviewed")
        self.assertIn("fidelity signature", status["missing"])

    def test_missing_statement_signature(self):
        fidelity = self.fidelity()
        status = self.status(self.env(fidelity))
        self.assertEqual(status["headline"], "judged-unreviewed")
        self.assertIn("statement signature", status["missing"])

    def test_counterexample_at_a_junk_value_is_rejected_in_signed_review(self):
        # The formal statement divides by n, and Lean's n / 0 = 0 gives a counterexample at n = 0 that the
        # intended claim (n >= 1) excludes. The signed review says the formalization is unfaithful.
        fidelity = self.fidelity("unfaithful")
        status = self.status(self.env(self.statement, fidelity))
        self.assertNotEqual(status["headline"], "refuted-certified")
        self.assertIn("unfaithful", status["blocked"])

    def test_judge_rejection_wins(self):
        fidelity = self.fidelity()
        status = self.status(self.env(self.statement, fidelity, result="fail"))
        self.assertEqual(status["headline"], "judge-rejected")

    def test_partial_fidelity_is_invalid_within_scope(self):
        fidelity = self.fidelity("partial", scope="n below 100")
        status = self.status(self.env(self.statement, fidelity))
        self.assertEqual(status["headline"], "refuted-certified")
        self.assertEqual(status["verdict"], "INVALID within scope (n below 100)")

    def test_proof_and_refutation_is_a_conflict(self):
        fidelity = self.fidelity()
        self.pass_check("claim")
        status = self.status(self.env(self.statement, fidelity))
        self.assertEqual(status["headline"], "conflict")


if __name__ == "__main__":
    unittest.main()
