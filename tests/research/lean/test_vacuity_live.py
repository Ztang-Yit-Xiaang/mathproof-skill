"""S2.4.T1.1 on real Lean: the witness goal is generated from the frozen statement, and the gate re-runs
each witness. Needs Lean and Mathlib; runs in lean.yml.

Covers linear-004 (Example 7): the repair "assume A invertible" is vacuous for a nonempty index type,
and its vacuity proof is flagged, while the symmetric repair has a witness (A = 0). A scope of n ≥ 1
is part of the goal, so a witness that drops it, or proves it at n = 0 with `sorry`, fails.
"""

import unittest
from pathlib import Path

from _lean_support import ACTOR, REPO_PROJECT, temp_dir
from mathproof_core import statement as st
from mathproof_core import witness as wt
from mathproof_core.ledger import Ledger
from mathproof_core.status import derive_status

INVERTIBLE = ("∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ), "
              "IsUnit A → A * A = 0 → A = 0")
SYMMETRIC = "∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.transpose = A → A * A = 0 → A = 0"
SCOPED = "∀ n : ℕ, 1 ≤ n → n * 1 = n"

INVERTIBLE_VACUOUS = """import Challenge

theorem invertible_repair_vacuous : ¬ ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n)
    (A : Matrix n n ℝ) (_ : IsUnit A) (_ : A * A = 0), True := by
  rintro ⟨n, _, _, _, A, hA, h, -⟩
  exact (hA.mul hA).ne_zero h
"""
SYMMETRIC_WITNESS = """import Challenge

theorem symmetric_repair_witness : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (A : Matrix n n ℝ)
    (_ : A.transpose = A) (_ : A * A = 0), True :=
  ⟨Fin 1, inferInstance, inferInstance, 0, by simp, by simp, trivial⟩
"""
SCOPE_DROPPED = """import Challenge

theorem scope_one_witness : ∃ (_ : ℕ), True := ⟨0, trivial⟩
"""
SCOPE_AT_ZERO = """import Challenge

theorem scope_one_witness : ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨0, sorry, trivial⟩
"""
SCOPE_AT_ONE = """import Challenge

theorem scope_one_witness : ∃ (n : ℕ) (_ : 1 ≤ n), True := ⟨1, le_rfl, trivial⟩
"""
# The kernel check is switched off through an option name built from strings (as in
# tests/lean_check/fail_kernel_skip.lean), so `False` is "proved" with no axioms and gives a witness
# for the vacuous repair. Only the kernel replay can catch it.
FORGED_WITNESS = """import Challenge
open Lean Elab Command
run_cmd liftCoreM <|
  withOptions (fun o => o.setBool (Name.mkStr `debug "skipKernelTC") true) <|
    addDecl <| Declaration.thmDecl {
      name := `false_thm, levelParams := [], type := mkConst ``False,
      value := mkConst ``True.intro }

theorem invertible_repair_witness : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n)
    (A : Matrix n n ℝ) (_ : IsUnit A) (_ : A * A = 0), True := False.elim false_thm
"""


class VacuityLiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = temp_dir()
        cls.root = Path(cls._tmp.name)
        cls.ledger = Ledger.init(cls.root / "ledger")
        for claim, name, prop in (("l4/invertible", "invertible_repair", INVERTIBLE),
                                  ("l4/symmetric", "symmetric_repair", SYMMETRIC),
                                  ("l4/scoped", "scope_one", SCOPED)):
            cls.ledger.append("claim_created", claim, {"text": prop, "kind": "theorem"}, ACTOR)
            st.record_statement(cls.ledger, claim, name, prop, actor=ACTOR)

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def witness(self, claim, text, mode="satisfiable"):
        path = self.root / f"{claim.replace('/', '_')}_{mode}.lean"
        path.write_text(text, encoding="utf-8")
        return wt.record_witness(self.ledger, claim, path, mode, REPO_PROJECT)["data"]

    def vacuity(self, claim):
        return derive_status(self.ledger.read(), claim, {})

    def test_invertible_repair_is_flagged_vacuous(self):
        data = self.witness("l4/invertible", INVERTIBLE_VACUOUS, "vacuous")
        self.assertEqual(data["result"], "pass", data["problem"])
        status = self.vacuity("l4/invertible")
        self.assertEqual(status["axes"]["vacuity"]["state"], "vacuous")
        self.assertIn("vacuous hypotheses", status["blocked"])

    def test_vacuity_proof_is_not_a_witness(self):
        data = self.witness("l4/invertible", INVERTIBLE_VACUOUS.replace("invertible_repair_vacuous",
                                                                        "invertible_repair_witness"))
        self.assertEqual(data["result"], "fail")

    def test_a_witness_forged_with_the_kernel_off_fails_replay(self):
        data = self.witness("l4/invertible", FORGED_WITNESS)
        self.assertEqual(data["result"], "fail")
        self.assertIn("kernel replay", data["problem"])
        self.assertNotEqual(self.vacuity("l4/invertible")["axes"]["vacuity"]["state"], "witnessed")

    def test_symmetric_repair_has_a_witness(self):
        data = self.witness("l4/symmetric", SYMMETRIC_WITNESS)
        self.assertEqual(data["result"], "pass", data["problem"])
        self.assertEqual(self.vacuity("l4/symmetric")["axes"]["vacuity"]["state"], "witnessed")

    def test_generated_goal_keeps_the_scope(self):
        goal = wt.goal(self.ledger, "l4/scoped", REPO_PROJECT)
        self.assertIn("1 ≤ n", goal["goal"])
        self.assertEqual([b["prop"] for b in goal["binders"]], [False, True])

    def test_a_witness_that_drops_the_scope_fails(self):
        data = self.witness("l4/scoped", SCOPE_DROPPED)
        self.assertEqual(data["result"], "fail")
        self.assertIn("not the generated goal", data["problem"])

    def test_a_witness_at_zero_cannot_meet_a_scope_of_one(self):
        data = self.witness("l4/scoped", SCOPE_AT_ZERO)
        self.assertEqual(data["result"], "fail")
        self.assertIn("sorry", data["problem"])

    def test_a_witness_at_one_meets_the_scope(self):
        data = self.witness("l4/scoped", SCOPE_AT_ONE)
        self.assertEqual(data["result"], "pass", data["problem"])


if __name__ == "__main__":
    unittest.main()
