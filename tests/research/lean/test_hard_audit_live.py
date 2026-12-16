"""Exercise the generated theorems with real Lean and synthetic inputs only."""
from pathlib import Path
import subprocess
import sys
import unittest

from _lean_support import ROOT, core_project, temp_dir
from hard_fixtures import fixtures

sys.path.insert(0, str(ROOT / "scripts"))
from hard_cases import suite


class LiveAudit(unittest.TestCase):
    def test_lean_refuses_a_changed_verdict_or_table(self):
        _, src = suite(fixtures()[:8])
        with temp_dir() as tmp:
            root = Path(tmp)
            project = core_project(root)
            file = root / "Audit.lean"
            for old, new in (("", ""), ("(0, 0, true, false, [])", "(1, 0, true, false, [])"),
                             ("true, true", "false, true")):
                trial = src.replace(old, new, 1)
                if old:
                    self.assertNotEqual(src, trial)
                file.write_text(trial, encoding="utf-8")
                proc = subprocess.run(["lake", "env", "lean", str(file)], cwd=project,
                                      capture_output=True, text=True, timeout=120)
                if old:
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn("false", proc.stdout)
                else:
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
