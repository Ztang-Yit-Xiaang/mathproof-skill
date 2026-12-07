"""S2.4.T1.1: satisfiability witnesses for frozen statements (REQ-013).

The goal is generated from the frozen claim theorem's binders by `lean_witness.lean`, never written
by hand: `∃ (x₁ : A₁) … (xₙ : Aₙ), True` over every variable, instance, and hypothesis. A witness
file imports the compiled Challenge and proves `NAME_witness : goal`, or `NAME_vacuous : ¬ goal`
when the hypotheses cannot all hold. The gate re-runs the check and records a `witness` event.

The vacuity axis reads `witnessed`, `vacuous`, `waived` (only with a verified signature), or
`unknown`. A witness clears the "vacuity witness" gate of a proof; it shows the hypotheses are
consistent, and the status says it does not show non-triviality or non-circularity. A vacuous
statement is blocked. No Lean runs here; `tests/research/lean/test_vacuity_live.py` runs the driver.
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
CLAIM = "inv/c1"
GOAL = "∃ (n : ℕ) (_ : 1 ≤ n), True"
MEANING = "consistent"


def no_lean(record, project):
    return {"type": None, "defined_in_statement": []}


class Runner:
    """Stands in for `witness.run_check`: records its calls and returns a fixed report."""

    def __init__(self, result="pass", problem=None, goal=GOAL, error=None):
        self.result, self.problem, self.goal, self.error = result, problem, goal, error
        self.calls = []

    def __call__(self, record, source, mode, project):
        self.calls.append({"record": record, "source": source, "mode": mode, "project": project})
        if self.error:
            raise wt.WitnessError(self.error)
        return {"result": self.result, "problem": self.problem, "goal": self.goal,
                "axioms": ["propext"] if self.result == "pass" else ["sorryAx"]}


class Case(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.ledger = Ledger.init(self.root / "ledger")
        self.ledger.append("claim_created", CLAIM, {"text": "Every n ≥ 1 has f n > n.", "kind": "theorem"}, CLI)
        self.statement, _ = st.record_statement(self.ledger, CLAIM, "foo", "∀ n : ℕ, 1 ≤ n → n + 1 > n",
                                                project="p", actor=CLI, compiler=no_lean)
        self.file = self.root / "W.lean"
        self.file.write_text("import Challenge\n\ntheorem foo_witness : ∃ (n : ℕ) (_ : 1 ≤ n), True :=\n"
                             "  ⟨1, le_rfl, trivial⟩\n", encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def witness(self, mode="satisfiable", runner=None, claim=CLAIM):
        return wt.record_witness(self.ledger, claim, self.file, mode, self.root / "project",
                                 runner=runner or Runner())

    def events(self, kind="witness"):
        return [e for e in self.ledger.read() if e["kind"] == kind]

    def status(self, env=None):
        return derive_status(self.ledger.read(), CLAIM, env or {})

    def cli(self, *args):
        return subprocess.run([sys.executable, str(LAUNCHER), *args], capture_output=True, text=True,
                              env=os.environ.copy())


class RecordTests(Case):
    def test_a_passing_witness_is_recorded_against_the_frozen_statement(self):
        runner = Runner()
        event = self.witness(runner=runner)
        data = event["data"]
        self.assertEqual(event["kind"], "witness")
        self.assertEqual(event["actor"]["role"], "gate")
        self.assertEqual(data["statement"], self.statement["data"]["artifact"])
        self.assertEqual((data["mode"], data["decl"], data["result"], data["goal"]),
                         ("satisfiable", "foo_witness", "pass", GOAL))
        self.assertEqual(self.ledger.get_artifact(data["artifact"]), self.file.read_bytes())
        self.assertEqual(data["tier"], "local")
        self.assertEqual(runner.calls[0]["record"]["name"], "foo")
        self.assertEqual(runner.calls[0]["source"], self.file.read_bytes())

    def test_vacuous_mode_targets_the_vacuous_declaration(self):
        data = self.witness("vacuous")["data"]
        self.assertEqual((data["mode"], data["decl"]), ("vacuous", "foo_vacuous"))

    def test_a_failing_witness_is_recorded_with_its_problem(self):
        data = self.witness(runner=Runner("fail", "foo_witness uses the axiom sorryAx"))["data"]
        self.assertEqual((data["result"], data["problem"]), ("fail", "foo_witness uses the axiom sorryAx"))

    def test_an_environment_failure_records_nothing(self):
        with self.assertRaises(wt.WitnessError):
            self.witness(runner=Runner(error="Lean could not run"))
        self.assertEqual(self.events(), [])

    def test_a_claim_without_a_statement_is_refused(self):
        self.ledger.append("claim_created", "inv/c2", {"text": "Other.", "kind": "theorem"}, CLI)
        runner = Runner()
        with self.assertRaisesRegex(wt.WitnessError, "statement"):
            self.witness(runner=runner, claim="inv/c2")
        self.assertEqual((runner.calls, self.events()), ([], []))

    def test_an_unknown_mode_is_refused(self):
        with self.assertRaises(wt.WitnessError):
            self.witness("trivial")
        self.assertEqual(self.events(), [])

    def test_kernel_bypassing_source_fails_before_lean_runs(self):
        for text in ("theorem foo_witness : ∃ (n : ℕ) (_ : 1 ≤ n), True := sorry",
                     "axiom cheat : False", "set_option debug.skipKernelTC true in\ntheorem x : True := trivial",
                     "unsafe def f : Nat := 0"):
            with self.subTest(text=text):
                self.file.write_text("import Challenge\n\n" + text + "\n", encoding="utf-8")
                report = wt.run_check(st.load(self.ledger, CLAIM), self.file.read_bytes(), "satisfiable",
                                      self.root)  # a real project is never reached
                self.assertEqual(report["result"], "fail")
                self.assertIn("the witness uses", report["problem"])

    def test_a_comment_mentioning_sorry_is_not_a_problem(self):
        self.assertEqual(wt.source_problems(b"-- no sorry here\n/- axiom -/\ntheorem t : True := trivial\n"), [])

    def test_a_malformed_driver_report_records_nothing(self):
        for bad in ({"result": "pass", "problem": None, "goal": GOAL},  # no axioms
                    {"result": "ok", "problem": None, "goal": GOAL, "axioms": []},
                    {"result": "pass", "problem": "x", "goal": GOAL, "axioms": []},
                    {"result": "fail", "problem": None, "goal": GOAL, "axioms": []},
                    {"result": "pass", "problem": None, "goal": 3, "axioms": []}):
            with self.subTest(bad=bad), self.assertRaises(wt.WitnessError):
                wt.record_witness(self.ledger, CLAIM, self.file, "satisfiable", self.root,
                                  runner=lambda *a, report=bad: report)
        self.assertEqual(self.events(), [])

    def test_declaration_names(self):
        record = st.load(self.ledger, CLAIM)
        self.assertEqual((wt.decl_name(record, "satisfiable"), wt.decl_name(record, "vacuous")),
                         ("foo_witness", "foo_vacuous"))


class AxisTests(Case):
    def test_no_witness_is_unknown(self):
        self.assertEqual(self.status()["axes"]["vacuity"]["state"], "unknown")

    def test_a_passing_witness_reads_witnessed_with_what_it_does_not_show(self):
        self.witness()
        vacuity = self.status()["axes"]["vacuity"]
        self.assertEqual(vacuity["state"], "witnessed")
        self.assertIn(MEANING, vacuity["meaning"])
        self.assertIn("non-trivial", vacuity["meaning"])
        self.assertIn("circular", vacuity["meaning"])

    def test_a_failing_witness_changes_nothing(self):
        self.witness(runner=Runner("fail", "not the goal"))
        self.assertEqual(self.status()["axes"]["vacuity"]["state"], "unknown")

    def test_a_vacuous_statement_is_blocked(self):
        self.witness("vacuous")
        status = self.status()
        self.assertEqual(status["axes"]["vacuity"]["state"], "vacuous")
        self.assertIn("vacuous hypotheses", status["blocked"])

    def test_vacuous_wins_over_a_witness_with_a_warning(self):
        self.witness()
        self.witness("vacuous")
        status = self.status()
        self.assertEqual(status["axes"]["vacuity"]["state"], "vacuous")
        self.assertTrue(any("vacu" in w for w in status["warnings"]))

    def test_a_witness_for_another_statement_does_not_count(self):
        event = self.witness()
        forged = dict(event["data"], statement="0" * 64)
        self.ledger.append("witness", CLAIM, forged, GATE)
        events = [e for e in self.ledger.read() if e["seq"] != event["seq"]]
        self.assertEqual(derive_status(events, CLAIM, {})["axes"]["vacuity"]["state"], "unknown")

    def test_malformed_witness_events_are_ignored_not_fatal(self):
        for data in ({"goal": "g", "artifact": "a" * 64},
                     {"goal": "g", "artifact": "a" * 64, "statement": self.statement["data"]["artifact"],
                      "mode": "satisfiable", "result": "maybe"},
                     {"goal": "g", "artifact": "a" * 64, "statement": self.statement["data"]["artifact"],
                      "mode": 3, "result": "pass"}):
            self.ledger.append("witness", CLAIM, data, GATE)
        self.assertEqual(self.status()["axes"]["vacuity"]["state"], "unknown")


class WaiverTests(Case):
    def waiver(self, what="vacuity witness"):
        return self.ledger.append("waiver", CLAIM, {"what": what, "reason": "the hypotheses are standard",
                                                    "signature": "pending"}, CLI)

    def signed(self, event, judgment="waiver"):
        return {"signed": [{"claim": CLAIM, "target_seq": event["seq"], "judgment": judgment,
                            "target_event": Ledger.event_hash(event)}]}

    def test_an_unsigned_waiver_changes_nothing(self):
        self.waiver()
        status = self.status()
        self.assertEqual(status["axes"]["vacuity"]["state"], "unknown")
        self.assertTrue(any("waiver" in w for w in status["warnings"]))

    def test_a_signed_waiver_reads_waived(self):
        event = self.waiver()
        self.assertEqual(self.status(self.signed(event))["axes"]["vacuity"]["state"], "waived")

    def test_a_signature_of_another_judgment_kind_does_not_count(self):
        event = self.waiver()
        self.assertEqual(self.status(self.signed(event, "fidelity"))["axes"]["vacuity"]["state"], "unknown")

    def test_a_waiver_of_something_else_does_not_waive_the_witness(self):
        event = self.waiver("assumption audit")
        self.assertEqual(self.status(self.signed(event))["axes"]["vacuity"]["state"], "unknown")

    def test_a_signed_waiver_does_not_override_a_vacuity_proof(self):
        event = self.waiver()
        self.witness("vacuous")
        status = self.status(self.signed(event))
        self.assertEqual(status["axes"]["vacuity"]["state"], "vacuous")
        self.assertIn("vacuous hypotheses", status["blocked"])


class GateTests(Case):
    """The "vacuity witness" gate of a judged proof. Challenge and dependency check are still missing."""

    def judged_env(self, extra_signed=()):
        check = self.ledger.append("check", CLAIM, {"artifact": "f" * 64, "target_decl": "foo", "polarity": "claim",
                                                    "result": "pass", "report_hash": "b" * 64, "pins": {},
                                                    "tier": "local"}, GATE)
        return {"judged": [{"claim": CLAIM, "seq": check["seq"], "artifact": "f" * 64, "target_decl": "foo",
                            "polarity": "claim", "challenge_hash": self.statement["data"]["challenge_hash"],
                            "result": "pass"}],
                "signed": list(extra_signed)}

    def test_judged_proof_without_a_witness_misses_it(self):
        self.assertIn("vacuity witness", self.status(self.judged_env())["missing"])

    def test_a_witness_clears_the_gate(self):
        self.witness()
        status = self.status(self.judged_env())
        self.assertNotIn("vacuity witness", status["missing"])
        self.assertEqual(status["missing"], ["statement signature", "fidelity signature", "challenge", "dependency check",
                                             "binder enumeration"])
        self.assertEqual(status["headline"], "judged-unreviewed")

    def test_a_signed_waiver_clears_the_gate(self):
        waiver = self.ledger.append("waiver", CLAIM, {"what": "vacuity witness", "reason": "r", "signature": "s"}, CLI)
        signed = {"claim": CLAIM, "target_seq": waiver["seq"], "judgment": "waiver",
                  "target_event": Ledger.event_hash(waiver)}
        self.assertNotIn("vacuity witness", self.status(self.judged_env([signed]))["missing"])

    def test_a_vacuous_proof_keeps_the_gate_and_is_blocked(self):
        self.witness("vacuous")
        status = self.status(self.judged_env())
        self.assertIn("vacuity witness", status["missing"])
        self.assertIn("vacuous hypotheses", status["blocked"])
        self.assertFalse(status["verdict"].startswith(("VALID", "CONDITIONALLY")))

    def test_with_unbuilt_gates_stubbed_a_witness_clears_its_gate(self):
        """The witness clears its gate even when the unbuilt gates are stubbed as met."""
        self.witness()
        with patch("mathproof_core.status._NOT_YET", ()):
            status = self.status(self.judged_env())
        self.assertNotIn("vacuity witness", status["missing"])


class ReportTests(Case):
    def test_report_shows_the_vacuity_line_and_its_meaning(self):
        self.witness()
        report = render_report(self.ledger, CLAIM).lower()
        self.assertIn("vacuity", report)
        self.assertIn("witnessed", report)
        self.assertIn("non-trivial", report)

    def test_report_flags_vacuous_hypotheses(self):
        self.witness("vacuous")
        self.assertIn("vacuous", render_report(self.ledger, CLAIM).lower())


class CliTests(Case):
    def test_witness_cannot_be_added_by_hand(self):
        run = self.cli("event", "add", "--dir", str(self.ledger.directory), "--claim", CLAIM, "--kind", "witness",
                       "--data", json.dumps({"goal": "g", "artifact": "a" * 64}))
        self.assertNotEqual(run.returncode, 0)

    def test_check_without_a_lean_project_records_nothing(self):
        run = self.cli("witness", "check", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                       "--mode", "satisfiable", "--project", str(self.root / "no-project"), str(self.file))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertIn("nothing recorded", run.stderr)
        self.assertNotIn("Traceback", run.stderr)
        self.assertEqual(self.events(), [])

    def test_goal_without_a_lean_project_fails_cleanly(self):
        run = self.cli("witness", "goal", "--dir", str(self.ledger.directory), "--claim", CLAIM,
                       "--project", str(self.root / "no-project"))
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertNotIn("Traceback", run.stderr)

    def test_check_of_a_claim_without_a_statement_fails_cleanly(self):
        self.ledger.append("claim_created", "inv/c2", {"text": "Other.", "kind": "theorem"}, CLI)
        run = self.cli("witness", "check", "--dir", str(self.ledger.directory), "--claim", "inv/c2",
                       "--mode", "satisfiable", "--project", str(self.root), str(self.file))
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("statement", run.stderr)
        self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
