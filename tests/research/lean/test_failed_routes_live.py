"""A real Lean attempt, a reduced reproducer, an exact retry and a repair."""

import json
from pathlib import Path
import subprocess
import sys
import unittest

from _lean_support import ACTOR, core_project, temp_dir
from _paths import SCRIPTS
from mathproof_core.ledger import Ledger


class LiveRoutes(unittest.TestCase):
    def test_reproduce_skip_and_repair(self):
        with temp_dir() as tmp:
            root = Path(tmp)
            project = core_project(root)
            ledger = Ledger.init(root / "inv")
            ledger.append("claim_created", "inv/one", {"kind": "lemma", "text": "True"}, ACTOR)
            file = root / "Attempt.lean"
            source = "def irrelevant : Nat := 42\n\nexample : True := by\n  exact (0 : Nat)\n"
            file.write_text(source, encoding="utf-8")
            cli = [sys.executable, str(SCRIPTS / "mathproof.py")]
            where = ["--dir", str(ledger.directory), "--claim", "inv/one", "--json"]

            def attempt(expected):
                run = subprocess.run([*cli, "route", "try", str(file), "--project", str(project),
                                      *where, "--max-probes", "4"], capture_output=True, text=True)
                self.assertEqual(run.returncode, expected, run.stderr + run.stdout)
                return json.loads(run.stdout)

            first = attempt(1)
            self.assertEqual(first["outcome"], "failed")
            self.assertEqual(file.read_text(), source)
            self.assertEqual(attempt(1)["outcome"], "reused")
            shown = subprocess.check_output([*cli, "route", "show", *where, "--event", str(first["seq"])], text=True)
            fragment = json.loads(shown)["source"]
            self.assertEqual(fragment, "example : True := by\n  exact (0 : Nat)\n")
            file.write_text(fragment)
            rerun = subprocess.run([*cli, "lean", "try", str(file), "--project", str(project), "--json"],
                                   capture_output=True, text=True)
            self.assertEqual(rerun.returncode, 1, rerun.stderr)
            error = json.loads(rerun.stdout)["errors"][0]
            self.assertEqual(error["line"], 2)
            self.assertEqual(error["message"], first["report"]["errors"][0]["message"])
            file.write_text(source.replace("(0 : Nat)", "True.intro"))
            self.assertEqual(attempt(0)["outcome"], "clean")
            self.assertEqual([e["kind"] for e in ledger.read()], ["claim_created", "failed_route"])
