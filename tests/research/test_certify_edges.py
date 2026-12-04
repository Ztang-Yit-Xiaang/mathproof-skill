"""Direct checks for certificate shape, strict arithmetic, and atomic rejection."""

import json
from unittest.mock import patch

from test_certify import CertCase, CLAIM, CLI, GATE
from mathproof_core import certify
from mathproof_core.triage import TriageError


class CertEdgeTests(CertCase):
    def test_nonfinite_json_witness_is_rejected_without_storing_anything(self):
        path = self.cert(n=float("nan"))
        with patch("mathproof_core.certify._run_check", side_effect=[
                {"margin": "1"}, {"margin": "1"}, {"margin": "0"}]):
            self.rejected(path)
        self.assertEqual(list(self.ledger.artifacts_dir.iterdir()), [])

    def test_bad_shapes_and_repeated_hypotheses_store_nothing(self):
        path = self.cert()
        body = json.loads(path.read_text())
        for malformed in ([], {}, dict(body, witness=[]), dict(body, hypothesis_checks={}),
                          dict(body, conclusion_check=[]), dict(body, trace=[]),
                          dict(body, hypothesis_checks=body["hypothesis_checks"] * 2),
                          dict(body, hypothesis_checks=[None])):
            with self.subTest(body=malformed):
                path.write_text(json.dumps(malformed))
                self.rejected(path)
                self.assertEqual(list(self.ledger.artifacts_dir.iterdir()), [])

    def test_bad_numeric_responses_store_nothing_even_after_hypotheses_pass(self):
        path = self.cert(conclusion={"method": "interval", "check": self.script("")})
        for response in ({"lo": "2", "hi": "1"}, {"lo": 0, "hi": "0"}, {"lo": "0"},
                         {"lo": "NaN", "hi": "0"}, {"lo": "-1", "hi": "1/0"},
                         {"unsupported": True}, {"lo": "-1", "hi": "0", "extra": "0"}):
            with self.subTest(response=response):
                with patch("mathproof_core.certify._run_check", side_effect=[
                        {"margin": "1"}, {"margin": "1"}, response]):
                    self.rejected(path)
                self.assertEqual(list(self.ledger.artifacts_dir.iterdir()), [])

    def test_script_errors_are_certificate_errors_and_store_nothing(self):
        path = self.cert()
        with patch("mathproof_core.certify._run_check", side_effect=[
                {"margin": "1"}, {"margin": "1"}, TriageError("check timed out")]):
            self.rejected(path)
        self.assertEqual(list(self.ledger.artifacts_dir.iterdir()), [])

    def test_interval_hypothesis_needs_a_strictly_positive_lower_bound(self):
        path = self.cert()
        body = json.loads(path.read_text())
        body["hypothesis_checks"][0]["method"] = "interval"
        path.write_text(json.dumps(body))
        with patch("mathproof_core.certify._run_check", return_value={"lo": "0", "hi": "1"}):
            self.rejected(path)
        with patch("mathproof_core.certify._run_check", side_effect=[
                {"lo": "1/3", "hi": "1/2"}, {"margin": "1"}, {"margin": "0"}]):
            event = certify.certify(self.ledger, CLAIM, path)
        self.assertEqual(event["data"]["certificate"]["method"], "interval")
        self.assertEqual(self.status()["axes"]["computational"]["certificates"], 1)

    def test_lean_step_must_be_valid_and_belong_to_this_claim(self):
        self.ledger.append("claim_created", "inv/other", {"text": "Other.", "kind": "theorem"}, CLI)
        step = self.ledger.append("check", "inv/other", {
            "artifact": "a" * 64, "target_decl": "h", "polarity": "step", "result": "pass",
            "report_hash": "b" * 64, "pins": {}, "tier": "local"}, GATE)
        path = self.cert()
        body = json.loads(path.read_text())
        for seq in (step["seq"], True):
            with self.subTest(seq=seq):
                body["hypothesis_checks"][0] = {"hypothesis": "n >= 1", "method": "lean", "step": seq}
                path.write_text(json.dumps(body))
                self.rejected(path)

    def test_active_hypotheses_are_recorded_in_assumption_order(self):
        path = self.cert()
        body = json.loads(path.read_text())
        body["hypothesis_checks"].reverse()
        path.write_text(json.dumps(body))
        with patch("mathproof_core.certify._run_check", side_effect=[
                {"margin": "1"}, {"margin": "1"}, {"margin": "0"}]):
            event = certify.certify(self.ledger, CLAIM, path)
        self.assertEqual([c["hypothesis"] for c in event["data"]["certificate"]["hypothesis_checks"]],
                         ["n >= 1", "n is odd"])
