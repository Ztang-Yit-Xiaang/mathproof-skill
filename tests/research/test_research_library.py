"""S2.1.T12: the research library's pin, and how the checker, judge and verify hold to it. No Lean runs.

The checker's behavior with a real library build is in tests/lean_check/test_library.py.
"""

import importlib.util
import json
import os
import tempfile
import unittest
from pathlib import Path

import _paths
from mathproof_core import authority, judge

ROOT = Path(__file__).resolve().parents[2]


def load_checker():
    spec = importlib.util.spec_from_file_location("lean_check_under_test", _paths.SCRIPTS / "lean_check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


lean_check = load_checker()
LAKEFILE = ('name = "p"\nversion = "0.1.0"\n\n[leanOptions]\nautoImplicit = false\nrelaxedAutoImplicit = false\n\n'
            '[[require]]\nname = "mathlib"\n\n[[lean_lib]]\nname = "Other"\n\n[[lean_lib]]\nname = "MathProofLib"\n')


class PinTests(unittest.TestCase):
    def test_the_committed_library_matches_the_pin(self):
        self.assertEqual(lean_check.library_hash(ROOT / "lean"), lean_check.RESEARCH_LIB_HASH,
                         "a library file changed: update RESEARCH_LIB_HASH in lean_check.py")

    def test_the_judge_reads_the_same_pin(self):
        self.assertEqual(judge.pins()["research_library"], lean_check.RESEARCH_LIB_HASH)

    def test_the_repository_lakefile_passes_the_lakefile_check(self):
        self.assertEqual(lean_check.library_problems(ROOT / "lean"), [])


class HashTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.project = Path(self._tmp.name)
        (self.project / "MathProofLib").mkdir()
        (self.project / "MathProofLib.lean").write_text("import MathProofLib.A\n", encoding="utf-8")
        (self.project / "MathProofLib" / "A.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
        (self.project / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
        self.base = lean_check.library_hash(self.project)

    def test_no_root_file_means_no_library(self):
        (self.project / "MathProofLib.lean").unlink()
        self.assertIsNone(lean_check.library_hash(self.project))

    def test_editing_a_file_changes_the_hash(self):
        (self.project / "MathProofLib" / "A.lean").write_text("theorem a : True := by trivial\n", encoding="utf-8")
        self.assertNotEqual(lean_check.library_hash(self.project), self.base)

    def test_editing_the_root_file_changes_the_hash(self):
        (self.project / "MathProofLib.lean").write_text("import MathProofLib.A\n-- x\n", encoding="utf-8")
        self.assertNotEqual(lean_check.library_hash(self.project), self.base)

    def test_adding_any_file_changes_the_hash(self):
        for name in ("B.lean", "notes.txt", "sub/C.lean"):
            with self.subTest(name=name):
                path = self.project / "MathProofLib" / name
                path.parent.mkdir(exist_ok=True)
                path.write_text("x\n", encoding="utf-8")
                self.assertNotEqual(lean_check.library_hash(self.project), self.base)
                path.unlink()

    def test_renaming_a_file_changes_the_hash(self):
        (self.project / "MathProofLib" / "A.lean").rename(self.project / "MathProofLib" / "B.lean")
        self.assertNotEqual(lean_check.library_hash(self.project), self.base)

    def test_a_symlinked_file_is_no_library(self):
        outside = self.project / "outside.lean"
        outside.write_text("theorem a : True := trivial\n", encoding="utf-8")
        (self.project / "MathProofLib" / "A.lean").unlink()
        os.symlink(outside, self.project / "MathProofLib" / "A.lean")
        self.assertIsNone(lean_check.library_hash(self.project))

    def test_a_symlinked_library_directory_is_no_library(self):
        real = self.project / "real"
        (self.project / "MathProofLib").rename(real)
        os.symlink(real, self.project / "MathProofLib")
        self.assertIsNone(lean_check.library_hash(self.project))

    def test_an_unreadable_file_is_no_library_rather_than_a_crash(self):
        path = self.project / "MathProofLib" / "A.lean"
        path.chmod(0)
        self.addCleanup(path.chmod, 0o644)
        if os.access(path, os.R_OK):
            self.skipTest("running as a user who can read anything")
        self.assertIsNone(lean_check.library_hash(self.project))
        self.assertTrue(lean_check.library_problems(self.project)[0].startswith("library-missing"))

    def test_the_hash_does_not_depend_on_where_the_project_is(self):
        other = Path(self._tmp.name, "moved")
        (other / "MathProofLib").mkdir(parents=True)
        for rel in ("MathProofLib.lean", "MathProofLib/A.lean"):
            (other / rel).write_bytes((self.project / rel).read_bytes())
        self.assertEqual(lean_check.library_hash(other), self.base)


class LakefileTests(HashTests):
    """`library_problems` with the pin set to this project's library, so only the lakefile decides."""

    def problems(self, lakefile):
        (self.project / "lakefile.toml").write_text(lakefile, encoding="utf-8")
        saved = lean_check.RESEARCH_LIB_HASH
        lean_check.RESEARCH_LIB_HASH = self.base
        try:
            return lean_check.library_problems(self.project)
        finally:
            lean_check.RESEARCH_LIB_HASH = saved

    def test_a_plain_lakefile_is_accepted(self):
        self.assertEqual(self.problems(LAKEFILE), [])

    def test_a_library_not_at_the_pin_is_refused(self):
        self.assertTrue(lean_check.library_problems(self.project)[0].startswith("library-not-pinned"))

    def test_keys_that_change_how_the_library_builds_are_refused(self):
        cases = {
            "srcDir on the library": LAKEFILE + 'srcDir = "elsewhere"\n',
            "roots on another library": LAKEFILE.replace('name = "Other"\n', 'name = "Other"\nroots = ["MathProofLib.A"]\n'),
            "package moreLeanArgs": 'moreLeanArgs = ["-Ddebug.skipKernelTC=true"]\n' + LAKEFILE,
            "a kernel option": LAKEFILE.replace("autoImplicit = false\n", "autoImplicit = false\n'debug.skipKernelTC' = true\n", 1),
            "an option set to true": LAKEFILE.replace("autoImplicit = false", "autoImplicit = true", 1),
            "the library declared twice": LAKEFILE + '\n[[lean_lib]]\nname = "MathProofLib"\n',
            "no library": LAKEFILE.replace('\n[[lean_lib]]\nname = "MathProofLib"\n', ""),
            "not TOML": "name = \n",
        }
        for label, text in cases.items():
            with self.subTest(label):
                problems = self.problems(text)
                self.assertEqual(len(problems), 1, problems)
                self.assertTrue(problems[0].startswith("library-not-verifiable"), problems)

    def test_a_lakefile_lean_beside_the_toml_is_refused(self):
        # Lake reads lakefile.lean first, so it would decide how the library builds.
        (self.project / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
        problems = self.problems(LAKEFILE)
        self.assertEqual(len(problems), 1, problems)
        self.assertIn("lakefile.lean", problems[0])

    def test_a_project_without_a_toml_lakefile_is_refused(self):
        (self.project / "lakefile.toml").unlink()
        saved = lean_check.RESEARCH_LIB_HASH
        lean_check.RESEARCH_LIB_HASH = self.base
        try:
            self.assertTrue(lean_check.library_problems(self.project)[0].startswith("library-not-verifiable"))
        finally:
            lean_check.RESEARCH_LIB_HASH = saved


class ImportTests(unittest.TestCase):
    def header(self, *modules):
        return {"isModule": False, "imports": [{"module": "Init", "isMeta": True}]
                + [{"module": m, "isMeta": False} for m in modules]}

    def test_the_library_is_importable_only_when_pinned(self):
        self.assertFalse(lean_check.import_allowed("MathProofLib.Modular"))
        self.assertTrue(lean_check.import_allowed("MathProofLib.Modular", library=True))
        self.assertTrue(lean_check.import_allowed("MathProofLib", library=True))

    def test_the_pin_allows_no_other_root(self):
        for module in ("MathProofLibX.A", "Evil", "Evil.MathProofLib"):
            self.assertFalse(lean_check.import_allowed(module, library=True))

    def test_an_unpinned_library_import_says_why(self):
        problems = lean_check.header_problems(self.header("Mathlib", "MathProofLib.BSS"))
        self.assertEqual(len(problems), 1)
        self.assertIn("import-not-allowed: MathProofLib.BSS", problems[0])
        self.assertIn("does not match the pinned hash", problems[0])
        self.assertEqual(lean_check.header_problems(self.header("Mathlib", "MathProofLib.BSS"), library=True), [])

    def test_the_audit_refuses_an_unpinned_library_import(self):
        audit = {"import_problems": [], "is_module": False, "imports": ["Init", "MathProofLib.BSS"],
                 "core_mismatches": [], "unsafe": [], "constants": {"t": []},
                 "declarations": [{"name": "t", "type": "True", "type_explicit": "True", "kind": "theorem",
                                   "statement_uses": []}]}
        _, problems = lean_check.audit_problems(audit, [])
        self.assertIn("import-not-allowed: MathProofLib.BSS", problems)
        self.assertEqual(lean_check.audit_problems(audit, [], library=True)[1], [])

    def test_a_file_without_the_library_does_not_need_it(self):
        self.assertFalse(lean_check.imports_library(self.header("Mathlib")))
        self.assertTrue(lean_check.imports_library(self.header("MathProofLib.Defs")))


class JudgeTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)

    def test_the_judge_project_declares_the_library(self):
        self.assertIn('[[lean_lib]]\nname = "MathProofLib"\n', judge.lakefile("v1"))

    def test_install_copies_the_pinned_library(self):
        root = self.tmp / "project"
        root.mkdir()
        digest = judge.install_library(root)
        self.assertEqual(digest, lean_check.RESEARCH_LIB_HASH)
        self.assertEqual(lean_check.library_hash(root), lean_check.RESEARCH_LIB_HASH)

    def test_install_refuses_a_library_that_does_not_match_the_pin(self):
        source = self.tmp / "source"
        (source / "MathProofLib").mkdir(parents=True)
        for path in lean_check.library_files(ROOT / "lean"):
            target = source / path.relative_to(ROOT / "lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(path.read_bytes())
        (source / "MathProofLib" / "Defs.lean").write_text("-- changed\n", encoding="utf-8")
        root = self.tmp / "project"
        root.mkdir()
        with self.assertRaisesRegex(judge.JudgeError, "not the pinned"):
            judge.install_library(root, source)

    def test_install_refuses_a_missing_library(self):
        root = self.tmp / "project"
        root.mkdir()
        with self.assertRaisesRegex(judge.JudgeError, "missing"):
            judge.install_library(root, self.tmp / "nothing")

    def test_prepare_installs_the_library_before_fetching_anything(self):
        seen = []

        def runner(cmd, cwd, timeout):
            seen.append((cmd, lean_check.library_hash(cwd)))
            return {"rc": 0, "seconds": 0, "output": ""}

        judge.prepare_project(self.tmp / "project", runner)
        self.assertEqual(seen[0], (["lake", "update"], lean_check.RESEARCH_LIB_HASH))


class VerifyTests(unittest.TestCase):
    def report(self, **overrides):
        base = {"format": judge.FORMAT, "judge_version": judge.JUDGE_VERSION, "ledger_path": "ledger",
                "ledger_genesis": "a" * 64, "ledger_seq": 0, "ledger_head": "b" * 64, **judge.pins(),
                "sandboxed": True, "permitted_axioms": judge.PERMITTED_AXIOMS, "definition_names": [],
                "notes": [], "results": []}
        base.update(overrides)
        return base

    def test_a_report_at_the_pin_passes_the_library_check(self):
        problem = authority._shape_problem(self.report())
        self.assertFalse(problem and "library" in problem, problem)

    def test_a_report_from_a_different_library_is_refused(self):
        for value in ("0" * 64, None):
            with self.subTest(value=value):
                report = self.report(research_library=value)
                if value is None:
                    del report["research_library"]
                self.assertEqual(authority._shape_problem(report),
                                 "report's research library hash differs from this checker's pin")


if __name__ == "__main__":
    unittest.main()
