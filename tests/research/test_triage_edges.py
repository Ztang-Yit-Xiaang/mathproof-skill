"""Direct checks for triage protocol errors, undecided evidence, and budget exemption."""

import io
import json
import subprocess
from contextlib import redirect_stdout
from unittest.mock import patch

from test_triage import TriageCase, TRUE_VIOLATION
from mathproof_core import budget, triage
from mathproof_core.cli import main


class TriageEdgeTests(TriageCase):
    def test_malformed_responses_store_neither_events_nor_artifacts(self):
        seq = self.experiment([{"n": 3}])
        path = self.script(TRUE_VIOLATION)
        unsupported = '{"unsupported": true}'
        cases = [
            ["not JSON"],
            ["[]"],
            ['{"unsupported": 1}'],
            ['{"margin": "1", "unsupported": true}'],
            ['{"margin": "1/0"}'],
            [unsupported, '{"lo": "2", "hi": "1"}'],
            [unsupported, '{"lo": 0.1, "hi": "1"}'],
            [unsupported, '{"lo": "0"}'],
            [unsupported, unsupported, '{"margin": 1}'],
            [unsupported, unsupported, '{"margin": "not a decimal"}'],
            [unsupported, unsupported, '{"margin": "NaN"}'],
            [unsupported, unsupported, '{"margin": "Infinity"}'],
        ]
        for responses in cases:
            with self.subTest(responses=responses):
                runs = [subprocess.CompletedProcess([], 0, response, "") for response in responses]
                with patch("mathproof_core.triage.subprocess.run", side_effect=runs):
                    with self.assertRaises(triage.TriageError):
                        triage.triage(self.ledger, seq, path)
                self.assertEqual(self.triages(), [])
                self.assertEqual(list(self.ledger.artifacts_dir.iterdir()), [])

    def test_interval_straddling_zero_stays_candidate_without_decimal_support(self):
        seq = self.experiment([{"n": 3}])
        responses = [{"unsupported": True}, {"lo": "-1/3", "hi": "1/3"},
                     {"unsupported": True}, {"unsupported": True}]
        with patch("mathproof_core.triage._run_check", side_effect=responses):
            [result] = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        self.assertEqual((result["classification"], result["method"]), ("candidate", "interval"))

    def test_decimal_needs_two_positive_margins_to_clear_a_candidate(self):
        seq = self.experiment([{"n": 3}])
        path = self.script(TRUE_VIOLATION)
        for margins in (("-1", "-1"), ("0", "1"), ("1", None)):
            with self.subTest(margins=margins):
                responses = [{"unsupported": True}, {"unsupported": True}]
                responses += [{"margin": margin} if margin is not None else {"unsupported": True}
                              for margin in margins]
                with patch("mathproof_core.triage._run_check", side_effect=responses):
                    [result] = triage.triage(self.ledger, seq, path)
                self.assertEqual((result["classification"], result["method"]), ("candidate", "decimal"))

    def test_every_mode_gets_a_fresh_working_directory_and_request(self):
        seq = self.experiment([{"n": 3}])
        path = self.script('''
import json, sys
from pathlib import Path
request = json.load(sys.stdin)
assert request["violation"] == {"n": 3}
assert not Path("marker").exists()
Path("marker").touch()
if request["mode"] == "decimal":
    assert request["digits"] in (50, 100)
    print(json.dumps({"margin": "1"}))
else:
    assert request["digits"] is None
    print(json.dumps({"unsupported": True}))
''')
        [result] = triage.triage(self.ledger, seq, path)
        self.assertEqual(result["classification"], "numerical-artifact")
        self.assertEqual([(item["mode"], item["digits"]) for item in result["evidence"]],
                         [("exact", None), ("interval", None), ("decimal", 50), ("decimal", 100)])

    def test_cli_triage_remains_available_after_budget_exhaustion(self):
        seq = self.experiment([{"n": 3}])
        budget.set_budget(self.ledger, attempts=1, wall_seconds=0)
        self.assertEqual(budget.state(self.ledger)["exhausted"], "wall_seconds")
        output = io.StringIO()
        with redirect_stdout(output):
            code = main(["experiment", "triage", "--dir", str(self.ledger.directory),
                         "--event", str(seq), "--check", str(self.script(TRUE_VIOLATION)), "--json"])
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(output.getvalue())[0]["classification"], "strong-candidate")
