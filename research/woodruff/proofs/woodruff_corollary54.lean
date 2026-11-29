import Mathlib
import MathProofLib.Modular
import MathProofLib.BSS

/-!
Woodruff, "Sketching as a Tool for Numerical Linear Algebra" (arXiv 1411.4357), §4.2.1,
Corollary 54. The proof is our own; the layers it uses are in the shared library (`MathProofLib`).

Survey text: "Let V = {v₁, …, vₙ} be a decomposition of the identity, where vᵢ ∈ ℝᵏ (k < n) and
Σᵢ vᵢvᵢᵀ = I_k; let A = {a₁, …, aₙ} be an arbitrary set of vectors, where aᵢ ∈ ℝ^ℓ. Let
W ∈ ℝ^{ξ×ℓ} be a randomly chosen sparse subspace embedding with ξ = O(n²/ε²) < ℓ, for some
0 < ε < 1. Consider a new set of vectors B = {Wa₁, …, Waₙ}. Run Algorithm 2 with V, B, and some
integer r such that k < r ≤ n. Let the output of this be a set of weights sᵢ ≥ 0, at most r of
which are non-zero. Then, with probability at least 0.99, λ_k(Σᵢ sᵢvᵢvᵢᵀ) ≥ (1 − √(k/r))² and
Tr(Σᵢ sᵢaᵢaᵢᵀ) ≤ (1+ε)/(1−ε)·Tr(Σᵢ aᵢaᵢᵀ) = (1+ε)/(1−ε)·Σᵢ ‖aᵢ‖²."

Encoding.
* W is the sparse embedding (CountSketch) of our Theorem 9 file, with the same hypotheses on
  `h` and `σ`; Waᵢ is `sketch (h ω) (σ ω) (a i)`. O(n²/ε²) is made explicit as ξ ≥ 200n²/ε².
  The efficiency condition ξ < ℓ plays no role in correctness and is dropped.
* "The output of Algorithm 2" is read through Algorithm 2's guarantee (our Theorem 50) on the input
  (V, B): nonnegative weights, at most r non-zero, the λ_k bound, and Σ sᵢ‖Waᵢ‖² ≤ Σ ‖Waᵢ‖². The
  claim has two parts on one event of probability ≥ 0.99:
  (1) such weights exist (so the claim is not vacuous), and
  (2) every nonnegative s with Σ sᵢ‖Waᵢ‖² ≤ Σ ‖Waᵢ‖² satisfies the (1+ε)/(1−ε) trace bound.
  The λ_k bound does not depend on W and is part of (1).
* λ_k ≥ c is the quadratic-form inequality, as in our Theorem 50 file.
-/

open MeasureTheory ProbabilityTheory

/-- The sketch of a vector: bucket `j` collects `σ i * v i` over the coordinates `i` hashed to `j`. -/
def sketch {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (v : Fin n → ℝ) : Fin r → ℝ :=
  fun j => ∑ i, if h i = j then σ i * v i else 0

namespace MathProofLib.C54

open MeasureTheory ProbabilityTheory Matrix

theorem woodruff_corollary54 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k ℓ ξ : ℕ} (v : Fin n → Fin k → ℝ)
    (hv : ∀ a b : Fin k, ∑ i, v i a * v i b = if a = b then 1 else 0)
    (a : Fin n → Fin ℓ → ℝ) (r : ℕ) (hkn : k < n) (hkr : k < r) (hrn : r ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hξ : 200 * (n : ℝ) ^ 2 / ε ^ 2 ≤ ξ)
    (h : Ω → Fin ℓ → Fin ξ) (σ : Ω → Fin ℓ → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin ℓ, i ≠ j → ∀ a b : Fin ξ,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (ξ : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin ℓ), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.99 ≤ μ {ω |
      (∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ (Finset.univ.filter fun i => s i ≠ 0).card ≤ r ∧
        (∀ x : Fin k → ℝ, (1 - Real.sqrt (k / r)) ^ 2 * ∑ b, x b ^ 2 ≤
          ∑ i, s i * (∑ b, v i b * x b) ^ 2) ∧
        ∑ i, s i * ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 ≤ ∑ i, ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2) ∧
      ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) →
        ∑ i, s i * ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 ≤ ∑ i, ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 →
        ∑ i, s i * ∑ j, a i j ^ 2 ≤ (1 + ε) / (1 - ε) * ∑ i, ∑ j, a i j ^ 2} := by
  -- the embedding event of our Theorem 9, applied to the ℓ×n matrix with columns aᵢ
  set A' : Matrix (Fin ℓ) (Fin n) ℝ := fun j i => a i j with hA'
  have hr9 : 2 * (n : ℝ) ^ 2 / ((1 / 100) * ε ^ 2) ≤ ξ := by
    have : 2 * (n : ℝ) ^ 2 / ((1 / 100) * ε ^ 2) = 200 * (n : ℝ) ^ 2 / ε ^ 2 := by
      field_simp; ring
    rw [this]; exact hξ
  have h9 := woodruff_theorem9 μ A' ε (1 / 100) hε (by norm_num) (by norm_num) hr9 h σ hmeas
    σmeas hpair σsign σfour hσind
  have hcol : ∀ i, A'.mulVec (Pi.single i 1) = a i := fun i => by
    ext j; simp [hA', Matrix.mulVec, dotProduct, Pi.single_apply]
  calc ENNReal.ofReal 0.99 = ENNReal.ofReal (1 - 1 / 100) := by norm_num
    _ ≤ _ := h9
    _ ≤ _ := measure_mono fun ω hω => by
      simp only [Set.mem_setOf_eq] at hω ⊢
      set b : Fin n → Fin ξ → ℝ := fun i => sketch (h ω) (σ ω) (a i) with hb
      have hemb : ∀ i, (1 - ε) * ∑ j, a i j ^ 2 ≤ ∑ j, b i j ^ 2 ∧
          ∑ j, b i j ^ 2 ≤ (1 + ε) * ∑ j, a i j ^ 2 := fun i => by
        have := hω (Pi.single i 1)
        rw [hcol i] at this
        exact this
      refine ⟨woodruff_theorem50 v hv b r hkn hkr hrn, fun s hs hsb => ?_⟩
      have h1 : (1 - ε) * ∑ i, s i * ∑ j, a i j ^ 2 ≤ ∑ i, s i * ∑ j, b i j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (hemb i).1 (hs i)
          linarith
      have h2 : ∑ i, ∑ j, b i j ^ 2 ≤ (1 + ε) * ∑ i, ∑ j, a i j ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hemb i).2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith

end MathProofLib.C54

theorem woodruff_corollary54 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k ℓ ξ : ℕ} (v : Fin n → Fin k → ℝ)
    (hv : ∀ a b : Fin k, ∑ i, v i a * v i b = if a = b then 1 else 0)
    (a : Fin n → Fin ℓ → ℝ) (r : ℕ) (hkn : k < n) (hkr : k < r) (hrn : r ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hξ : 200 * (n : ℝ) ^ 2 / ε ^ 2 ≤ ξ)
    (h : Ω → Fin ℓ → Fin ξ) (σ : Ω → Fin ℓ → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin ℓ, i ≠ j → ∀ a b : Fin ξ,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (ξ : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin ℓ), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.99 ≤ μ {ω |
      (∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ (Finset.univ.filter fun i => s i ≠ 0).card ≤ r ∧
        (∀ x : Fin k → ℝ, (1 - Real.sqrt (k / r)) ^ 2 * ∑ b, x b ^ 2 ≤
          ∑ i, s i * (∑ b, v i b * x b) ^ 2) ∧
        ∑ i, s i * ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 ≤ ∑ i, ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2) ∧
      ∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i) →
        ∑ i, s i * ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 ≤ ∑ i, ∑ j, sketch (h ω) (σ ω) (a i) j ^ 2 →
        ∑ i, s i * ∑ j, a i j ^ 2 ≤ (1 + ε) / (1 - ε) * ∑ i, ∑ j, a i j ^ 2} := by
  exact MathProofLib.C54.woodruff_corollary54 μ v hv a r hkn hkr hrn ε hε hε1 hξ h σ hmeas σmeas hpair σsign σfour hσind
