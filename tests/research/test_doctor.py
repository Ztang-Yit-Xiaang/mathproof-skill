"""Exercise the installed doctor from outside the checkout, without Lean or a real HOME."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from _paths import ROOT
from mathproof_core import judge


class DoctorTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        home = self.cwd / "home"
        self.skill = home / ".agents/skills/mathproof-skill"
        shutil.copytree(ROOT / "skill", self.skill, ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
        self.launcher = self.skill / "scripts/mathproof.py"
        self.tools = self.cwd / "bin"
        self.tools.mkdir()
        for name in ("lean", "lake", "git"):
            tool = self.tools / name
            tool.write_text("#!/bin/sh\necho invoked > ran\n", encoding="utf-8")
            tool.chmod(0o755)
        self.env = {"HOME": str(home), "PATH": str(self.tools)}
        self.project = self.cwd / "lean"
        self.pins = judge.pins()
        judge.install_library(self.project, ROOT / "lean")
        (self.project / "lakefile.toml").write_text(judge.lakefile(self.pins["mathlib_rev"]), encoding="utf-8")
        (self.project / "lean-toolchain").write_text(self.pins["toolchain"], encoding="utf-8")
        self.manifest = self.project / "lake-manifest.json"
        self.manifest.write_text(json.dumps({"packages": [{"name": "mathlib", "inputRev": self.pins["mathlib_rev"]}]}))
        self.olean = self.project / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        self.olean.parent.mkdir(parents=True)
        self.olean.touch()
        (home / ".mathproof").mkdir()
        (home / ".mathproof/lean").symlink_to(self.project, target_is_directory=True)

    def doctor(self, *args, status=0, human=False):
        command = [sys.executable, "-I", str(self.launcher), "doctor", *args]
        if not human:
            command.append("--json")
        run = subprocess.run(command, cwd=self.cwd, env=self.env, text=True, capture_output=True, timeout=15)
        self.assertEqual(run.returncode, status, run.stderr or run.stdout)
        self.assertEqual(run.stderr, "")
        self.assertFalse((self.cwd / "ran").exists())
        if human:
            return run.stdout
        report = json.loads(run.stdout)
        self.assertEqual(report["ok"], status == 0)
        self.assertEqual(bool(report["issues"]), status != 0)
        return report

    def test_installed_copy_resolves_paths_and_reports_local_pins_without_writes(self):
        before = {p: p.stat().st_mtime_ns for p in self.cwd.rglob("*")}
        report = self.doctor()
        self.assertEqual(before, {p: p.stat().st_mtime_ns for p in self.cwd.rglob("*")})
        self.assertEqual(report["skill"], str(self.skill))
        self.assertEqual(report["launcher"], str(self.launcher))
        self.assertEqual(report["project"], str(self.project))
        self.assertEqual(report["pins"], {"actual": self.pins, "expected": self.pins})
        self.assertEqual(report["library_problems"], [])
        self.assertTrue(report["mathlib_built"])
        self.assertEqual(report["mathlib_olean"], str(self.olean))
        checker = self.skill / "scripts/lean_check.py"
        self.assertEqual(report["checker"]["sha256"], hashlib.sha256(checker.read_bytes()).hexdigest())
        self.assertEqual(report["checker"]["version"], judge._checker().CHECKER_VERSION)
        self.assertEqual(report["judge_version"], judge.JUDGE_VERSION)
        self.assertEqual(report["tools"]["lake"], str(self.tools / "lake"))
        self.assertTrue({"doctor", "lean", "verify", "loop"} <= set(report["commands"]))

    def test_repeatable_comparison_is_exact_and_does_not_load_the_other_checker(self):
        clean = shutil.copytree(self.skill, self.cwd / "clean")
        cache = clean / "scripts/__pycache__"
        cache.mkdir(exist_ok=True)
        (cache / "junk").touch()
        (clean / "scripts/stale.pyc").touch()
        (clean / "stale.pyo").touch()
        stale = shutil.copytree(clean, self.cwd / "stale")
        (stale / "scripts/lean_audit.lean").unlink()
        (stale / "scripts/old.py").touch()
        (stale / "scripts/lean_check.py").write_text("open('ran', 'w').close()\n", encoding="utf-8")
        report = self.doctor("--compare", clean, "--compare", stale, status=1)
        same, diff = report["comparisons"]
        self.assertTrue(same["ok"])
        self.assertFalse(diff["ok"])
        self.assertEqual(same["runtime_sha256"], report["runtime_sha256"])
        self.assertNotEqual(diff["runtime_sha256"], report["runtime_sha256"])
        self.assertEqual(diff["path"], str(stale))
        self.assertEqual(diff["missing"], ["scripts/lean_audit.lean"])
        self.assertEqual(diff["extra"], ["scripts/old.py"])
        self.assertEqual(diff["changed"], ["scripts/lean_check.py"])
        text = self.doctor("--compare", stale, status=1, human=True)
        self.assertIn("changed: scripts/lean_check.py", text)
        self.assertIn(self.pins["research_library"], text)

    def test_missing_checker_cannot_fall_back_to_the_comparison(self):
        other = shutil.copytree(self.skill, self.cwd / "other")
        untrusted = other / "scripts/lean_check.py"
        untrusted.write_text("open('ran', 'w').close()\n", encoding="utf-8")
        checker = self.skill / "scripts/lean_check.py"
        checker.unlink()
        for linked in (False, True):
            if linked:
                checker.symlink_to(untrusted)
            report = self.doctor("--compare", other, status=1)
            self.assertIsNone(report["checker"]["version"])
            self.assertIn("linked checker", " ".join(report["issues"]))

    def test_library_declaration_is_checked_even_when_sources_match(self):
        (self.project / "lakefile.toml").write_text('name = "example"\n', encoding="utf-8")
        report = self.doctor(status=1)
        self.assertEqual(report["pins"]["actual"], self.pins)
        self.assertIn("library-not-verifiable", report["library_problems"][0])

    def test_explicit_missing_project_and_malformed_manifest(self):
        missing = self.cwd / "missing"
        report = self.doctor("--project", missing, status=1)
        self.assertEqual(report["project"], str(missing))
        self.assertFalse(report["mathlib_built"])
        self.assertFalse(missing.exists())
        for content in ("{", "[]", '{"packages":[null]}'):
            with self.subTest(content=content):
                self.manifest.write_text(content, encoding="utf-8")
                report = self.doctor(status=1)
                self.assertIn("lake-manifest.json", " ".join(report["issues"]))
                self.assertEqual(report["pins"]["actual"]["toolchain"], self.pins["toolchain"])
                self.assertIsNone(report["pins"]["actual"]["mathlib_rev"])

    def test_bad_pins_library_and_missing_build_and_tool_are_all_reported(self):
        (self.project / "lean-toolchain").write_text("old", encoding="utf-8")
        self.manifest.write_text('{"packages":[{"name":"mathlib","rev":"old"}]}', encoding="utf-8")
        (self.project / "MathProofLib.lean").write_text("-- changed\n", encoding="utf-8")
        self.olean.unlink()
        (self.tools / "lake").unlink()
        report = self.doctor(status=1)
        pins = report["pins"]["actual"]
        self.assertEqual((pins["toolchain"], pins["mathlib_rev"]), ("old", "old"))
        self.assertNotEqual(pins["research_library"], self.pins["research_library"])
        self.assertIn("library-not-pinned", report["library_problems"][0])
        self.assertFalse(report["mathlib_built"])
        self.assertIsNone(report["tools"]["lake"])
        self.assertIn("lake not found", " ".join(report["issues"]))


if __name__ == "__main__":
    unittest.main()
