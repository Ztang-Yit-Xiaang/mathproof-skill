"""S3.2.T1: precision escalation triage of experiment violations (REQ-062, DEC-007).

`triage` re-evaluates a recorded violation through a check script the user supplies. The script reads
one JSON request on stdin, `{"violation", "mode", "digits"}`, and prints one JSON object:

- mode `exact`: `{"margin": "<integer or p/q, as a string>"}`, computed in exact arithmetic;
- mode `interval`: `{"lo": "<p/q>", "hi": "<p/q>"}`, a rigorous enclosure of the margin;
- mode `decimal`: `{"margin": "<decimal string>"}`, computed with `digits` significant digits;
- any mode it cannot do: `{"unsupported": true}`.

The claim holds at the point if and only if the margin is positive. The driver tries exact, then interval,
then decimal at 50 and 100 digits, and classifies: `strong-candidate` (exact margin <= 0, or interval
hi <= 0), `numerical-artifact` (exact margin > 0, interval lo > 0, or both decimal margins > 0), or
`candidate` (undecided). With `require_exact`, only exact is accepted: there is no fallback, and a
JSON number where an exact string is required is an error, never read as a float. The script may use
mpmath, SymPy, or python-flint; the driver itself is stdlib-only. A triage event carries no status:
no classification refutes a claim.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from _paths import ROOT
from mathproof_core import triage
from mathproof_core.events import STATUS_BEARING_KINDS
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"
CLI = {"context_id": "t", "role": "cli", "kind": "self-declared"}

# sqrt(n^2 + 1) - n > 1/(2n + 1) holds for every n >= 1, but in floats at n = 1e8 the left side cancels to 0.
ROUNDOFF = r'''
import json, sys
from decimal import Decimal, getcontext
request = json.load(sys.stdin)
n = request["violation"]["n"]
if request["mode"] != "decimal":
    print(json.dumps({"unsupported": True})); sys.exit()
getcontext().prec = request["digits"]
margin = (Decimal(n * n + 1).sqrt() - n) - Decimal(1) / (2 * n + 1)
print(json.dumps({"margin": str(margin)}))
'''

# n^2 < 2^n fails at n = 2, 3, 4: integers, so exact.
TRUE_VIOLATION = r'''
import json, sys
request = json.load(sys.stdin)
n = request["violation"]["n"]
if request["mode"] != "exact":
    print(json.dumps({"unsupported": True})); sys.exit()
print(json.dumps({"margin": str(2 ** n - n * n)}))
'''

# x * (1/x) == 1, which floats break at x = 49; the margin is 1 when equal and -|difference| otherwise.
EXACT_ARTIFACT = r'''
import json, sys
from fractions import Fraction
request = json.load(sys.stdin)
x = Fraction(request["violation"]["x"])
if request["mode"] != "exact":
    print(json.dumps({"unsupported": True})); sys.exit()
d = x * (1 / x) - 1
print(json.dumps({"margin": "1" if d == 0 else str(-abs(d))}))
'''

# An interval enclosure of n^2 - 2^n + 1/2 (always away from 0 for integers): rigorous for the test's points.
INTERVAL = r'''
import json, sys
from fractions import Fraction
request = json.load(sys.stdin)
n = request["violation"]["n"]
if request["mode"] != "interval":
    print(json.dumps({"unsupported": True})); sys.exit()
m = Fraction(2 ** n - n * n) - Fraction(1, 2)
print(json.dumps({"lo": str(m - Fraction(1, 10)), "hi": str(m + Fraction(1, 10))}))
'''

# Answers the exact request with a JSON float: a float leak.
FLOAT_LEAK = r'''
import json, sys
request = json.load(sys.stdin)
print(json.dumps({"margin": 0.1}))
'''

# Decimal only, and the two precisions disagree in sign.
UNSTABLE = r'''
import json, sys
request = json.load(sys.stdin)
if request["mode"] != "decimal":
    print(json.dumps({"unsupported": True})); sys.exit()
print(json.dumps({"margin": "-1e-60" if request["digits"] == 50 else "1e-60"}))
'''

NOTHING = r'''
import json, sys
print(json.dumps({"unsupported": True}))
'''


class TriageCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.ledger = Ledger.init(self.root / "inv")
        self.ledger.append("claim_created", "inv/c", {"text": "A claim.", "kind": "theorem"}, CLI)

    def experiment(self, violations):
        event = self.ledger.append("experiment", "inv/c", {"code_hash": "c" * 64, "outcome": "completed",
                                                         "violations": violations}, CLI)
        return event["seq"]

    def script(self, text, name="check.py"):
        path = self.root / name
        path.write_text(text, encoding="utf-8")
        return path

    def triages(self):
        return [e for e in self.ledger.read() if e["kind"] == "triage"]


class ClassificationTests(TriageCase):
    def test_seeded_roundoff_violation_is_an_artifact(self):
        seq = self.experiment([{"point_ref": "n=1e8", "n": 10 ** 8, "magnitude": 5e-9, "precision": "float64"}])
        [result] = triage.triage(self.ledger, seq, self.script(ROUNDOFF))
        self.assertEqual((result["classification"], result["method"]), ("numerical-artifact", "decimal"))
        self.assertEqual([e["digits"] for e in result["evidence"] if e["mode"] == "decimal"], [50, 100])

    def test_seeded_true_violation_survives(self):
        seq = self.experiment([{"point_ref": "n=3", "n": 3}])
        [result] = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        self.assertEqual((result["classification"], result["method"]), ("strong-candidate", "exact"))

    def test_exact_arithmetic_clears_a_float_equality_failure(self):
        seq = self.experiment([{"point_ref": "x=49", "x": 49}])
        [result] = triage.triage(self.ledger, seq, self.script(EXACT_ARTIFACT))
        self.assertEqual(result["classification"], "numerical-artifact")

    def test_boundary_margin_zero_is_a_violation(self):
        seq = self.experiment([{"point_ref": "n=4", "n": 4}])  # 16 < 16 is false
        [result] = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        self.assertEqual(result["classification"], "strong-candidate")

    def test_interval_enclosure(self):
        seq = self.experiment([{"n": 3}, {"n": 10}])  # margins -1.5 and 923.5
        low, high = triage.triage(self.ledger, seq, self.script(INTERVAL))
        self.assertEqual((low["classification"], low["method"]), ("strong-candidate", "interval"))
        self.assertEqual(high["classification"], "numerical-artifact")

    def test_unstable_high_precision_stays_a_candidate(self):
        seq = self.experiment([{"n": 1}])
        [result] = triage.triage(self.ledger, seq, self.script(UNSTABLE))
        self.assertEqual(result["classification"], "candidate")

    def test_each_violation_or_one_by_index(self):
        seq = self.experiment([{"n": 3}, {"n": 2}, {"n": 5}])
        results = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        self.assertEqual([r["classification"] for r in results],
                         ["strong-candidate", "strong-candidate", "numerical-artifact"])
        [one] = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION), violation_index=2)
        self.assertEqual(one["violation_index"], 2)

    def test_no_classification_is_refuted(self):
        for text in (ROUNDOFF, TRUE_VIOLATION, EXACT_ARTIFACT, INTERVAL, UNSTABLE):
            seq = self.experiment([{"n": 3, "x": 7}, {"n": 40, "x": 49}])
            for result in triage.triage(self.ledger, seq, self.script(text)):
                self.assertIn(result["classification"], {"candidate", "numerical-artifact", "strong-candidate"})


class NoSilentFloatTests(TriageCase):
    def test_require_exact_does_not_fall_back(self):
        seq = self.experiment([{"n": 10 ** 8}])
        with self.assertRaises(triage.TriageError):
            triage.triage(self.ledger, seq, self.script(ROUNDOFF), require_exact=True)
        self.assertEqual(self.triages(), [])

    def test_float_where_exact_is_required_is_an_error(self):
        seq = self.experiment([{"n": 3}])
        with self.assertRaises(triage.TriageError) as caught:
            triage.triage(self.ledger, seq, self.script(FLOAT_LEAK))
        self.assertIn("exact", str(caught.exception))
        self.assertEqual(self.triages(), [])

    def test_require_exact_accepts_exact(self):
        seq = self.experiment([{"n": 3}])
        [result] = triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION), require_exact=True)
        self.assertEqual(result["method"], "exact")
        self.assertTrue(self.triages()[0]["data"]["require_exact"])

    def test_script_that_supports_nothing_is_an_error(self):
        seq = self.experiment([{"n": 3}])
        with self.assertRaises(triage.TriageError):
            triage.triage(self.ledger, seq, self.script(NOTHING))


class RecordTests(TriageCase):
    def test_event_names_the_experiment_and_stores_the_script(self):
        seq = self.experiment([{"n": 3}])
        path = self.script(TRUE_VIOLATION)
        triage.triage(self.ledger, seq, path)
        [event] = self.triages()
        self.assertEqual(event["claim"], "inv/c")
        data = event["data"]
        self.assertEqual((data["experiment_seq"], data["violation_index"]), (seq, 0))
        self.assertEqual(self.ledger.get_artifact(data["check_hash"]), path.read_bytes())
        self.assertEqual(data["violation"], {"n": 3})

    def test_all_or_nothing_when_one_violation_fails(self):
        seq = self.experiment([{"n": 3}, {"n": "not a number"}])
        with self.assertRaises(triage.TriageError):
            triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        self.assertEqual(self.triages(), [])

    def test_bad_references(self):
        seq = self.experiment([{"n": 3}])
        for kwargs in ({"experiment_seq": 0}, {"experiment_seq": 999}, {"experiment_seq": seq, "violation_index": 5}):
            with self.subTest(kwargs=kwargs), self.assertRaises(triage.TriageError):
                triage.triage(self.ledger, check_path=self.script(TRUE_VIOLATION), **kwargs)

    def test_timeout_is_an_error(self):
        seq = self.experiment([{"n": 3}])
        with self.assertRaises(triage.TriageError):
            triage.triage(self.ledger, seq, self.script("import time; time.sleep(5)"), timeout=1)


class NoStatusTests(TriageCase):
    def test_triage_carries_no_status(self):
        self.assertNotIn("triage", STATUS_BEARING_KINDS)
        seq = self.experiment([{"n": 3}])
        before = derive_status(self.ledger.read(), "inv/c", {})
        triage.triage(self.ledger, seq, self.script(TRUE_VIOLATION))
        after = derive_status(self.ledger.read(), "inv/c", {})
        self.assertEqual(after, before)
        self.assertNotIn("refuted", after["headline"])

    def test_cli_cannot_write_triage_by_hand(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "event", "add", "--dir", str(self.ledger.directory),
                              "--claim", "inv/c", "--kind", "triage", "--data", json.dumps({"classification": "x"})],
                             capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)


class CliTests(TriageCase):
    def run_cli(self, *args):
        return subprocess.run([sys.executable, str(LAUNCHER), "experiment", "triage", "--dir",
                               str(self.ledger.directory), *args], capture_output=True, text=True)

    def test_triage_prints_classifications(self):
        seq = self.experiment([{"n": 3}])
        run = self.run_cli("--event", str(seq), "--check", str(self.script(TRUE_VIOLATION)), "--json")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(json.loads(run.stdout)[0]["classification"], "strong-candidate")
        human = self.run_cli("--event", str(seq), "--check", str(self.script(TRUE_VIOLATION)), "--violation", "0")
        self.assertIn("strong-candidate", human.stdout)

    def test_failure_exits_two_without_traceback(self):
        seq = self.experiment([{"n": 10 ** 8}])
        run = self.run_cli("--event", str(seq), "--check", str(self.script(ROUNDOFF)), "--require-exact")
        self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
        self.assertNotIn("Traceback", run.stderr)


@unittest.skipUnless(__import__("importlib").util.find_spec("mpmath"), "mpmath not installed")
class MpmathScriptTests(TriageCase):
    def test_a_check_script_may_use_mpmath(self):
        text = ROUNDOFF.replace("from decimal import Decimal, getcontext", "import mpmath").replace(
            "getcontext().prec = request[\"digits\"]", "mpmath.mp.dps = request[\"digits\"]").replace(
            "margin = (Decimal(n * n + 1).sqrt() - n) - Decimal(1) / (2 * n + 1)",
            "margin = (mpmath.sqrt(mpmath.mpf(n * n + 1)) - n) - mpmath.mpf(1) / (2 * n + 1)").replace(
            "str(margin)", "mpmath.nstr(margin, 30)")
        seq = self.experiment([{"n": 10 ** 8}])
        [result] = triage.triage(self.ledger, seq, self.script(text))
        self.assertEqual(result["classification"], "numerical-artifact")


if __name__ == "__main__":
    unittest.main()
