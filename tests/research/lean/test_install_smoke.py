"""Run the installed launcher away from its checkout, with the actual Lean driver."""

import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from _lean_support import ROOT, REPO_PROJECT, temp_dir


class InstalledSkillTest(unittest.TestCase):
    def test_core_and_shared_library_from_clean_install(self):
        with temp_dir() as tmp:
            home = Path(tmp)
            (home / ".codex").mkdir()
            outside = home / "unrelated directory"
            outside.mkdir()
            env = dict(os.environ, HOME=tmp, ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
            env.pop("MATHPROOF_LEAN_PROJECT", None)
            subprocess.run(["bash", str(ROOT / "scripts/install.sh")], cwd=outside,
                           capture_output=True, env=env, check=True)
            skill = home / ".codex/skills/mathproof-skill"

            def run(*args):
                cmd = [sys.executable, "-B", str(skill / "scripts/mathproof.py"), *args, "--json"]
                result = subprocess.run(cmd, cwd=outside, env=env, capture_output=True, text=True, timeout=660)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                return json.loads(result.stdout)

            report = run("doctor", "--compare", str(ROOT / "skill"))
            self.assertEqual(Path(report["project"]), REPO_PROJECT.resolve())
            self.assertEqual(Path(report["skill"]), skill.resolve())
            self.assertIn("loop", report["commands"])
            for imports, proof in [("Init", "example : True := trivial"),
                                   ("MathProofLib", "example := @MathProofLib.sketch")]:
                source = outside / "Smoke.lean"
                source.write_text(f"import {imports}\n{proof}\n", encoding="utf-8")
                result = run("lean", "try", str(source), "--timeout", "600")
                self.assertFalse(result["errors"] or result["goals"])
