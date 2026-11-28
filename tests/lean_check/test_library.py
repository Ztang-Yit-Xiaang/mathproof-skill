#!/usr/bin/env python3
"""S2.1.T12: the local checker and the research library, on a small library that needs no Mathlib.

Each case builds a temporary Lake project holding a tiny `MathProofLib`, and runs a copy of the
checker whose pin is that library's hash, so a case runs in seconds rather than rebuilding the real
library. The real library's own pin is checked by test_pins.py and tests/research.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCRIPTS = ROOT / "skill" / "scripts"
sys.path.insert(0, str(SCRIPTS))
import lean_check  # noqa: E402

TOOLCHAIN = (ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8")
LAKEFILE = 'name = "libtest"\n\n[leanOptions]\nautoImplicit = false\n\n[[lean_lib]]\nname = "MathProofLib"\n'
CLEAN = "theorem lib_lemma : (1 : Nat) + 1 = 2 := rfl\n"
SORRY = "theorem lib_lemma : (1 : Nat) + 1 = 2 := sorry\n"
TARGET = "import MathProofLib.Core\n\ntheorem main_theorem : (1 : Nat) + 1 = 2 := lib_lemma\n"


class LibraryCheckTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)

    def project(self, core: str = CLEAN, lakefile: str = LAKEFILE) -> Path:
        project = self.tmp / "project"
        (project / "MathProofLib").mkdir(parents=True)
        (project / "lean-toolchain").write_text(TOOLCHAIN, encoding="utf-8")
        (project / "lakefile.toml").write_text(lakefile, encoding="utf-8")
        (project / "MathProofLib.lean").write_text("import MathProofLib.Core\n", encoding="utf-8")
        (project / "MathProofLib" / "Core.lean").write_text(core, encoding="utf-8")
        return project

    def checker(self, pin: str) -> Path:
        """A copy of the scripts whose checker pins `pin`."""
        copy = self.tmp / "scripts"
        if not copy.exists():
            copy.mkdir()
            for name in ("lean_check.py", "lean_audit.lean"):
                (copy / name).write_bytes((SCRIPTS / name).read_bytes())
        path = copy / "lean_check.py"
        text = re.sub(r'^RESEARCH_LIB_HASH = "[0-9a-f]{64}"', f'RESEARCH_LIB_HASH = "{pin}"',
                      path.read_text(encoding="utf-8"), count=1, flags=re.M)
        path.write_text(text, encoding="utf-8")
        return path

    def run_check(self, project: Path, pin: str | None = None) -> dict:
        target = self.tmp / "Target.lean"
        target.write_text(TARGET, encoding="utf-8")
        checker = self.checker(pin if pin is not None else lean_check.library_hash(project))
        proc = subprocess.run([sys.executable, str(checker), str(target), "--project", str(project), "--json",
                               "--require", "main_theorem"], capture_output=True, text=True, timeout=900)
        return json.loads(proc.stdout)

    def assertProblem(self, report: dict, pattern: str):
        self.assertEqual(report["status"], "FAIL", report["problems"])
        self.assertTrue(any(re.search(pattern, p) for p in report["problems"]), report["problems"])

    def test_a_pinned_library_can_be_imported(self):
        project = self.project()
        report = self.run_check(project)
        self.assertEqual(report["status"], "PASS", report["problems"])
        self.assertEqual(report["research_library"], lean_check.library_hash(project))
        self.assertEqual(report["stages"]["library"]["status"], "pass")

    def test_a_sorry_in_the_library_fails_the_proof_that_uses_it(self):
        report = self.run_check(self.project(SORRY))
        self.assertProblem(report, r"main_theorem depends on non-standard axioms: sorryAx")

    def test_a_library_that_does_not_match_the_pin_is_refused(self):
        project = self.project()
        pin = lean_check.library_hash(project)
        (project / "MathProofLib" / "Core.lean").write_text(CLEAN + "-- edited\n", encoding="utf-8")
        report = self.run_check(project, pin)
        self.assertProblem(report, r"library-not-pinned")
        self.assertProblem(report, r"import-not-allowed: MathProofLib\.Core")
        self.assertEqual(report["stages"]["compile"]["status"], "not run")

    def test_a_lakefile_that_changes_how_the_library_builds_is_refused(self):
        for extra in ('moreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n',
                      'srcDir = "elsewhere"\n'):
            with self.subTest(extra=extra):
                lakefile = LAKEFILE + extra if "srcDir" in extra else extra + LAKEFILE
                report = self.run_check(self.project(lakefile=lakefile))
                self.assertProblem(report, r"library-not-verifiable")
                self.assertEqual(report["stages"]["compile"]["status"], "not run")
                self._tmp.cleanup()
                self.tmp.mkdir()

    def test_the_real_pin_refuses_a_different_library(self):
        report = self.run_check(self.project(), lean_check.RESEARCH_LIB_HASH)
        self.assertProblem(report, r"import-not-allowed: MathProofLib\.Core \(the project's MathProofLib")


if __name__ == "__main__":
    unittest.main()
