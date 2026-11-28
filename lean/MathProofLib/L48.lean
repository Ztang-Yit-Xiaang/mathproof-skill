import MathProofLib.Frame

/-!
Woodruff, Lemma 48: the regression bound behind column selection.

Moved here from the kernel-checked Woodruff proof file `a3cbe0e1e77142a0…` (research/woodruff/ledger),
unchanged except for the namespace and the definitions shared through `MathProofLib.Defs`.
-/

namespace MathProofLib

open Frame in
/-- Our Lemma 48 (`cur/proofs/L48.lean`), without its two hypotheses that the proof never uses. -/
theorem lemma48_core {m n k c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) (hZ : Z.transpose * Z = 1)
    (E : Matrix (Fin m) (Fin n) ℝ) (hE : A = A * Z * Z.transpose + E)
    (S : Matrix (Fin n) (Fin c) ℝ)
    (W : Matrix (Fin c) (Fin k) ℝ) (hW : Z.transpose * S * W = 1) :
    (∃ X : Matrix (Fin c) (Fin n) ℝ, X.rank ≤ k ∧
      frob (A - A * S * X) ^ 2 ≤ frob E ^ 2 + frob (E * S * W) ^ 2) ∧
    ∀ P Xk : Matrix (Fin c) (Fin n) ℝ,
      (∀ X : Matrix (Fin c) (Fin n) ℝ, frob (A - A * S * P) ≤ frob (A - A * S * X)) →
      Xk.rank ≤ k →
      (∀ X : Matrix (Fin c) (Fin n) ℝ, X.rank ≤ k → frob (A - A * S * Xk) ≤ frob (A - A * S * X)) →
      frob (A - A * S * P) ^ 2 ≤ frob (A - A * S * Xk) ^ 2 ∧
        frob (A - A * S * Xk) ^ 2 ≤ frob E ^ 2 + frob (E * S * W) ^ 2 := by
  have hEZ : E * Z = 0 := by
    have h : E = A - A * Z * Z.transpose := eq_sub_of_add_eq' hE.symm
    rw [h, Matrix.sub_mul, Matrix.mul_assoc (A * Z), hZ, Matrix.mul_one, sub_self]
  have hsplit : A - A * S * (W * Z.transpose) = E - E * S * W * Z.transpose := by
    have h1 : A * S * (W * Z.transpose) = A * Z * Z.transpose + E * S * W * Z.transpose := by
      conv_lhs => rw [hE]
      rw [Matrix.add_mul, Matrix.add_mul]
      congr 1
      · rw [show A * Z * Z.transpose * S * (W * Z.transpose)
            = A * Z * (Z.transpose * S * W) * Z.transpose by simp only [Matrix.mul_assoc], hW,
          Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
    calc A - A * S * (W * Z.transpose)
        = (A * Z * Z.transpose + E) - (A * Z * Z.transpose + E * S * W * Z.transpose) := by
          rw [h1, ← hE]
      _ = E - E * S * W * Z.transpose := by abel
  have hfs : fs (A - A * S * (W * Z.transpose)) = fs E + fs (E * S * W) := by
    rw [hsplit, ← fs_transpose, Matrix.transpose_sub, Matrix.transpose_mul (E * S * W),
      Matrix.transpose_transpose]
    have hZE : Z.transpose * E.transpose = 0 := by
      rw [← Matrix.transpose_mul, hEZ, Matrix.transpose_zero]
    rw [pythag Z hZ E.transpose hZE, fs_transpose, fs_transpose]
  have hsq : ∀ M : Matrix (Fin m) (Fin n) ℝ, frob M ^ 2 = fs M := fun M => by
    rw [frob_eq, Real.sq_sqrt (fs_nonneg _)]
  have hsq' : ∀ M : Matrix (Fin m) (Fin k) ℝ, frob M ^ 2 = fs M := fun M => by
    rw [frob_eq, Real.sq_sqrt (fs_nonneg _)]
  have hrk : (W * Z.transpose).rank ≤ k :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width W)
  have hcand : frob (A - A * S * (W * Z.transpose)) ^ 2 ≤ frob E ^ 2 + frob (E * S * W) ^ 2 := by
    rw [hsq, hsq, hsq', hfs]
  refine ⟨⟨W * Z.transpose, hrk, hcand⟩, fun P Xk hP hXk hbest => ⟨?_, ?_⟩⟩
  · exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP Xk) 2
  · exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbest _ hrk) 2).trans hcand


/-- Woodruff, Lemma 48, from the core. The hypotheses `hck` and `hrank` are not needed. -/
theorem woodruff_lemma48 {m n k c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) (hZ : Z.transpose * Z = 1)
    (E : Matrix (Fin m) (Fin n) ℝ) (hE : A = A * Z * Z.transpose + E)
    (S : Matrix (Fin n) (Fin c) ℝ) (hck : k ≤ c) (hrank : (Z.transpose * S).rank = k)
    (W : Matrix (Fin c) (Fin k) ℝ) (hW : Z.transpose * S * W = 1) :
    (∃ X : Matrix (Fin c) (Fin n) ℝ, X.rank ≤ k ∧
      frob (A - A * S * X) ^ 2 ≤ frob E ^ 2 + frob (E * S * W) ^ 2) ∧
    ∀ P Xk : Matrix (Fin c) (Fin n) ℝ,
      (∀ X : Matrix (Fin c) (Fin n) ℝ, frob (A - A * S * P) ≤ frob (A - A * S * X)) →
      Xk.rank ≤ k →
      (∀ X : Matrix (Fin c) (Fin n) ℝ, X.rank ≤ k → frob (A - A * S * Xk) ≤ frob (A - A * S * X)) →
      frob (A - A * S * P) ^ 2 ≤ frob (A - A * S * Xk) ^ 2 ∧
        frob (A - A * S * Xk) ^ 2 ≤ frob E ^ 2 + frob (E * S * W) ^ 2 :=
  lemma48_core A Z hZ E hE S W hW

end MathProofLib
