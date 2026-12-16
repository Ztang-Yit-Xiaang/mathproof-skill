"""S2.5.T1: the file-based proof backend, the parts that need no Lean.

`mathproof lean try` reports errors and remaining goals and never touches a ledger. The tests that
run Lean are in lean/test_lean_try_live.py.
"""

import ast
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from _paths import ROOT, SCRIPTS
from mathproof_core import lean_try

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"

# Real `lake env lean --json` output (Lean v4.35.0), one message per line, plus noise Lake prints.
LEAN_OUTPUT = "\n".join([
    "info: project: no previous manifest, creating one from scratch",
    json.dumps({"caption": "", "data": "Type mismatch\n  rfl\nhas type\n  ?m.8 = ?m.8\nbut is expected to have type\n  1 = 2",
                "endPos": {"column": 25, "line": 1}, "fileName": "/tmp/x/Check.lean", "isSilent": False,
                "keepFullRange": False, "kind": "[anonymous]", "pos": {"column": 22, "line": 1}, "severity": "error"}),
    json.dumps({"caption": "", "data": "declaration uses `sorry`", "endPos": {"column": 10, "line": 3},
                "fileName": "/tmp/x/Check.lean", "isSilent": False, "keepFullRange": False, "kind": "hasSorry",
                "pos": {"column": 8, "line": 3}, "severity": "warning"}),
    json.dumps({"caption": "", "data": "unsolved goals\ncase left\np q : Prop\nhq : q\n⊢ p",
                "endPos": {"column": 13, "line": 7}, "fileName": "/tmp/x/Check.lean", "isSilent": False,
                "keepFullRange": False, "kind": "Tactic.unsolvedGoals", "pos": {"column": 44, "line": 6},
                "severity": "error"}),
    "not json at all {",
])


class ParseTests(unittest.TestCase):
    def test_synthetic_placeholder_blocks_an_otherwise_clean_report(self):
        def driver(cmd, cwd, deadline):
            warning = next(json.loads(line) for line in LEAN_OUTPUT.splitlines() if "hasSorry" in line)
            Path(cmd[-1]).write_text(json.dumps({"messages": [warning], "goals": []}), encoding="utf-8")
            return subprocess.CompletedProcess(cmd, 0)

        with tempfile.TemporaryDirectory() as tmp, patch.object(lean_try, "run_stage", side_effect=driver), \
                patch.object(lean_try.shutil, "which", return_value="lake"):
            path = Path(tmp) / "P.lean"
            path.write_text("example (P : Prop) : P := by apply?\n", encoding="utf-8")
            report = lean_try.try_file(path, tmp)
        self.assertIsNone(report["environment_error"])
        self.assertEqual(report["goals"], [])
        self.assertEqual([(w["kind"], w["severity"]) for w in report["warnings"]], [("hasSorry", "warning")])
        self.assertEqual([(e["kind"], e["severity"], e["line"]) for e in report["errors"]],
                         [("mathproof.incompleteProof", "error", 3)])

    def test_errors_carry_file_line_column_and_message(self):
        messages = lean_try.parse_messages(LEAN_OUTPUT, "Proof.lean")
        errors = [m for m in messages if m["severity"] == "error"]
        self.assertEqual(len(errors), 2)
        self.assertEqual(errors[0], {"file": "Proof.lean", "line": 1, "column": 22, "end_line": 1, "end_column": 25,
                                     "severity": "error", "kind": "[anonymous]",
                                     "message": errors[0]["message"]})
        self.assertTrue(errors[0]["message"].startswith("Type mismatch"))
        self.assertIn("⊢ p", errors[1]["message"])

    def test_warnings_kept_and_noise_ignored(self):
        messages = lean_try.parse_messages(LEAN_OUTPUT, "Proof.lean")
        self.assertEqual([m["severity"] for m in messages], ["error", "warning", "error"])
        self.assertEqual(messages[1]["kind"], "hasSorry")

    def test_file_is_the_name_given_not_the_temporary_copy(self):
        for message in lean_try.parse_messages(LEAN_OUTPUT, "a/b/Proof.lean"):
            self.assertEqual(message["file"], "a/b/Proof.lean")

    def test_empty_output(self):
        self.assertEqual(lean_try.parse_messages("", "P.lean"), [])


class NoStatusEffectTests(unittest.TestCase):
    """The backend only reads a proof; the gate alone decides acceptance (IF-proofbackend-v0)."""

    FORBIDDEN = {"ledger", "gate", "events", "status", "authority", "judge", "signature", "replay"}

    def test_module_imports_nothing_that_records(self):
        tree = ast.parse(Path(SCRIPTS, "mathproof_core", "lean_try.py").read_text(encoding="utf-8"))
        imported = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                imported.add((node.module or "").split(".")[-1])
                imported.update(alias.name.split(".")[0] for alias in node.names if node.level)
            elif isinstance(node, ast.Import):
                imported.update(alias.name.split(".")[-1] for alias in node.names)
        self.assertFalse(imported & self.FORBIDDEN, imported & self.FORBIDDEN)

    def test_command_has_no_ledger_option(self):
        run = subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", "--help"], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("--project", run.stdout)
        self.assertNotIn("--dir", run.stdout)
        self.assertNotIn("--claim", run.stdout)


class EnvironmentTests(unittest.TestCase):
    def test_missing_lake_is_a_structured_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory, "P.lean")
            source.write_text("theorem t : True := trivial\n", encoding="utf-8")
            env = dict(os.environ, PATH=directory)  # nothing on PATH: no lake, no elan
            run = subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", str(source), "--project", directory,
                                  "--json"], capture_output=True, text=True, env=env)
            self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
            self.assertNotIn("Traceback", run.stderr)
            report = json.loads(run.stdout)
            self.assertTrue(report["environment_error"])
            self.assertEqual(report["errors"], [])
            self.assertEqual(report["goals"], [])

    def test_missing_file(self):
        with tempfile.TemporaryDirectory() as directory:
            run = subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", str(Path(directory, "nope.lean")),
                                  "--project", directory, "--json"], capture_output=True, text=True)
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
