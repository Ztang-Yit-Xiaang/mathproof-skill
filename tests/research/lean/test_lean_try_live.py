"""S2.5.T1: `mathproof lean try` on real Lean. Needs Lean; runs in lean.yml.

Each `sorry` is a goal marker: the report lists the goal Lean has at it, taken from elaboration, in
source order. Errors keep the file, line and message. Nothing is recorded anywhere.
"""

import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path

from _lean_support import core_project, temp_dir
from _paths import ROOT

LAUNCHER = ROOT / "skill" / "scripts" / "mathproof.py"

CLEAN = "theorem t (a : Nat) : a + 0 = a := rfl\n"
ERROR = "theorem t : (1 : Nat) = 2 := rfl\n"
TACTIC_SORRY = "theorem t (a : Nat) : a + 0 = a := by\n  sorry\n"
TERM_SORRY = "theorem u (p q : Prop) (hq : q) : p ∧ q := ⟨sorry, hq⟩\n"
TWO_SORRIES = ("theorem v (p q : Prop) : p → q → p ∧ q := by\n"
               "  intro hp hq\n"
               "  constructor\n"
               "  · sorry\n"
               "  · sorry\n")
UNSOLVED = "theorem w (p q : Prop) (hq : q) : p ∧ q := by\n  constructor\n"


class LeanTryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = temp_dir()
        cls.root = Path(cls._tmp.name)
        cls.project = core_project(cls.root)

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def run_try(self, text, name="Proof.lean", extra=()):
        path = self.root / name
        path.write_text(text, encoding="utf-8")
        run = subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", str(path), "--project", str(self.project),
                              "--json", *extra], capture_output=True, text=True)
        self.assertNotIn("Traceback", run.stderr)
        return run.returncode, json.loads(run.stdout), path

    def test_clean_file(self):
        code, report, _ = self.run_try(CLEAN)
        self.assertEqual(code, 0, report)
        self.assertEqual((report["errors"], report["goals"]), ([], []))
        self.assertIsInstance(report["seconds"], (int, float))
        self.assertEqual(report["backend"], "file")

    def test_apply_suggestion_with_synthetic_sorry_is_incomplete(self):
        code, report, _ = self.run_try("theorem t (p q : Prop) (hq : q) : p ∧ q := by\n  apply?\n")
        self.assertEqual(code, 1, report)
        self.assertTrue(any(w["kind"] == "hasSorry" for w in report["warnings"]))
        self.assertEqual(report["errors"][0]["kind"], "mathproof.incompleteProof")
        self.assertEqual(report["errors"][0]["line"], 1)
        self.assertEqual(report["goals"], [])

    def test_unrelated_warning_does_not_block_feedback(self):
        code, report, _ = self.run_try("theorem t (unused : Nat) : True := trivial\n")
        self.assertEqual(code, 0, report)
        self.assertTrue(report["warnings"])
        self.assertEqual(report["errors"], [])

    def test_error_has_file_line_and_message(self):
        code, report, path = self.run_try(ERROR)
        self.assertEqual(code, 1)
        self.assertTrue(report["errors"])
        first = report["errors"][0]
        self.assertEqual(first["file"], str(path))
        self.assertEqual(first["line"], 1)
        self.assertTrue(first["message"])

    def test_tactic_sorry_goal(self):
        code, report, _ = self.run_try(TACTIC_SORRY)
        self.assertEqual(code, 1)
        self.assertEqual(report["errors"], [])
        self.assertEqual(len(report["goals"]), 1)
        goal = report["goals"][0]
        self.assertEqual((goal["line"], goal["column"]), (2, 2))
        self.assertIn("⊢ a + 0 = a", goal["goal"])
        self.assertIn("a : Nat", goal["goal"])

    def test_term_sorry_goal(self):
        code, report, _ = self.run_try(TERM_SORRY)
        self.assertEqual(code, 1)
        self.assertEqual(len(report["goals"]), 1)
        goal = report["goals"][0]
        self.assertEqual(goal["line"], 1)
        self.assertEqual(goal["column"], TERM_SORRY.index("sorry"))
        self.assertIn("⊢ p", goal["goal"])
        self.assertNotIn("⊢ p ∧ q", goal["goal"])

    def test_two_sorries_in_source_order(self):
        _, report, _ = self.run_try(TWO_SORRIES)
        goals = report["goals"]
        self.assertEqual([g["line"] for g in goals], [4, 5])
        self.assertIn("⊢ p", goals[0]["goal"])
        self.assertIn("⊢ q", goals[1]["goal"])
        self.assertIn("hp : p", goals[1]["goal"])

    def test_unsolved_goals_is_an_error(self):
        code, report, _ = self.run_try(UNSOLVED)
        self.assertEqual(code, 1)
        self.assertTrue(any("unsolved goals" in e["message"] and "⊢ p" in e["message"] for e in report["errors"]))

    def test_source_file_and_project_untouched(self):
        path = self.root / "Untouched.lean"
        path.write_text(TACTIC_SORRY, encoding="utf-8")
        before = hashlib.sha256(path.read_bytes()).hexdigest()
        listing = sorted(p.name for p in self.root.iterdir())
        subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", str(path), "--project", str(self.project),
                        "--json"], capture_output=True, text=True)
        self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), before)
        self.assertEqual(sorted(p.name for p in self.root.iterdir()), listing)

    def test_timeout_is_an_environment_failure(self):
        slow = "set_option maxRecDepth 100000 in\ntheorem s : (List.range 3000).foldl (· + ·) 0 = 4498500 := by decide\n"
        code, report, _ = self.run_try(slow, name="Slow.lean", extra=("--timeout", "1"))
        self.assertEqual(code, 2, report)
        self.assertTrue(report["environment_error"])

    def test_human_output(self):
        path = self.root / "Human.lean"
        path.write_text(TACTIC_SORRY, encoding="utf-8")
        run = subprocess.run([sys.executable, str(LAUNCHER), "lean", "try", str(path), "--project", str(self.project)],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 1)
        self.assertIn("⊢ a + 0 = a", run.stdout)
        self.assertIn(":2:2", run.stdout)


if __name__ == "__main__":
    unittest.main()
