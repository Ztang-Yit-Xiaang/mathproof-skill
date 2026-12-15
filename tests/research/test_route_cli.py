"""CLI behavior for failed routes, using synthetic Lean feedback."""

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import ANY, patch

import _paths
from mathproof_core import cli
from mathproof_core.budget import BudgetExhausted
from mathproof_core.ledger import Ledger

CLAIM = "inv/c1"
SUMMARY = {"seq": 7, "polarity": "claim", "cause": "type mismatch", "artifact": "a" * 64,
           "fragment": "b" * 64, "probes": 3, "reduction": "reduced", "fingerprint": "c" * 64}
CLEAN = {"backend": "file", "file": "Trial.lean", "errors": [], "warnings": [], "goals": [],
         "environment_error": None, "seconds": 0.2}
LOCATION = {"file": "Trial.lean", "line": 4, "column": 2}
FAILURE = dict(CLEAN, errors=[dict(LOCATION, severity="error", message="type mismatch\nexpected Nat")],
               warnings=[dict(LOCATION, severity="warning", message="unused variable")],
               goals=[dict(LOCATION, goal="n : Nat\n⊢ n = 0")])


def invoke(*args):
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = cli.main(args)
    return code, out.getvalue(), err.getvalue()


class RouteCliTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ledger = Ledger.init(Path(tmp.name, "inv"))
        self.ledger.append("claim_created", CLAIM, {"text": "A claim.", "kind": "theorem"},
                           {"role": "cli", "kind": "self-declared", "context_id": "test"})
        self.where = ("--dir", str(self.ledger.directory), "--claim", CLAIM)
        self.trial = ("route", "try", "Trial.lean", *self.where, "--project", "project")

    @patch("mathproof_core.cli.failed_routes.try_route")
    def test_try_defaults_json_and_exit_codes(self, attempt):
        for outcome, expected, route, report in (
            ("clean", 0, None, CLEAN),
            ("failed", 1, SUMMARY, FAILURE),
            ("reused", 1, SUMMARY, FAILURE),
            ("environment-error", 2, None, dict(CLEAN, environment_error="missing lake")),
        ):
            with self.subTest(outcome=outcome):
                attempt.return_value = {"outcome": outcome, "seq": route and route["seq"],
                                        "route": route, "report": report}
                code, out, err = invoke(*self.trial, "--json")
                self.assertEqual((code, err), (expected, ""))
                self.assertEqual(json.loads(out), attempt.return_value)
                attempt.assert_called_with(ANY, CLAIM, "Trial.lean", "project",
                                           polarity="claim", timeout=300, max_probes=8)
                self.assertEqual(attempt.call_args.args[0].directory, self.ledger.directory)

    @patch("mathproof_core.cli.failed_routes.try_route")
    def test_try_forwards_options_and_prints_original_feedback(self, attempt):
        route = dict(SUMMARY, polarity="negation", cause="type mismatch\n\x1b[31mextra")
        attempt.return_value = {"outcome": "reused", "seq": 7, "route": route, "report": FAILURE}
        code, out, err = invoke(*self.trial, "--polarity", "negation", "--timeout", "1.5", "--max-probes", "0")
        attempt.assert_called_once_with(ANY, CLAIM, "Trial.lean", "project",
                                        polarity="negation", timeout=1.5, max_probes=0)
        self.assertEqual((code, err), (1, ""))
        header, error, warning, goal = out.splitlines()
        for value in ("reused", "event 7", "negation", "type mismatch", SUMMARY["fragment"]):
            self.assertIn(value, header)
        self.assertNotIn("\x1b", out)
        self.assertIn("Trial.lean:4:2: error: type mismatch expected Nat", error)
        self.assertIn("warning: unused variable", warning)
        self.assertIn("goal: n : Nat ⊢ n = 0", goal)

    @patch("mathproof_core.cli.failed_routes.try_route")
    def test_budget_refusal_reaches_main(self, attempt):
        attempt.side_effect = BudgetExhausted("attempt limit reached")
        code, out, err = invoke(*self.trial)
        self.assertEqual((code, out), (3, ""))
        self.assertIn("attempt limit reached", err)

    @patch("mathproof_core.cli.failed_routes.list_routes")
    def test_list_defaults_to_both_and_can_filter(self, list_routes):
        other = dict(SUMMARY, seq=8, polarity="negation", reduction="partial\n\x1b[31mextra")
        list_routes.return_value = [SUMMARY, other]
        code, out, err = invoke("route", "list", *self.where)
        list_routes.assert_called_once_with(ANY, CLAIM, polarity=None)
        self.assertEqual((code, err), (0, ""))
        first, second = out.splitlines()
        self.assertIn("event 7", first)
        self.assertIn("event 8", second)
        self.assertIn("negation", second)
        self.assertNotIn("\x1b", out)
        list_routes.return_value = [other]
        code, out, err = invoke("route", "list", *self.where, "--polarity", "negation", "--json")
        list_routes.assert_called_with(ANY, CLAIM, polarity="negation")
        self.assertEqual((code, json.loads(out), err), (0, [other], ""))

    @patch("mathproof_core.cli.failed_routes.show_route")
    def test_show_preserves_source_exactly_or_returns_full_json(self, show_route):
        source = "example : 1 ≠ 1 := by\n  rfl"
        show_route.return_value = {"route": SUMMARY, "source": source}
        args = ("route", "show", *self.where, "--event", "7")
        self.assertEqual(invoke(*args), (0, source, ""))
        show_route.assert_called_once_with(ANY, CLAIM, 7)
        code, out, err = invoke(*args, "--json")
        self.assertEqual((code, json.loads(out), err), (0, show_route.return_value, ""))

    def test_empty_route_list_and_unknown_event(self):
        code, out, err = invoke("route", "list", *self.where, "--json")
        self.assertEqual((code, json.loads(out), err), (0, [], ""))
        code, out, err = invoke("route", "show", *self.where, "--event", "99")
        self.assertEqual((code, out), (1, ""))
        self.assertIn("error:", err)
        self.assertNotIn("Traceback", err)

    def test_failed_route_is_reserved_and_cannot_be_added_by_hand(self):
        before = self.ledger.read()
        code, out, err = invoke("event", "add", *self.where, "--kind", "failed_route", "--data", "{}")
        self.assertEqual((code, out), (1, ""))
        self.assertIn("dedicated command", err)
        self.assertEqual(self.ledger.read(), before)

    def test_route_argument_errors(self):
        for args in (("try", "Trial.lean"), ("list", "--polarity", "step"), ("show", "--event", "abc")):
            with self.subTest(args=args):
                self.assertEqual(invoke("route", *args, *self.where)[0], 2)

    @patch("mathproof_core.cli.try_file", return_value=FAILURE)
    def test_lean_try_keeps_multiline_feedback_without_a_ledger(self, try_file):
        code, out, err = invoke("lean", "try", "Trial.lean")
        try_file.assert_called_once_with("Trial.lean", None, 300)
        self.assertEqual((code, err), (1, ""))
        self.assertIn("error: type mismatch\nexpected Nat", out)
        self.assertIn("goal:\nn : Nat\n⊢ n = 0", out)
