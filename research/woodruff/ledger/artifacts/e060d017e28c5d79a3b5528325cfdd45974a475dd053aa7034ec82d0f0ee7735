import Mathlib
import MathProofLib.Modular

/-!
Woodruff, "Sketching as a Tool for Numerical Linear Algebra" (arXiv 1411.4357), Definition 12,
Theorem 13 and Theorem 14. The proofs are our own; the layers they use are in the shared library (`MathProofLib`).

Encoding.
* Definition 12, the (ε, δ, ℓ)-JL moment property of a random k×d matrix `S`: for every x with
  ‖x‖₂ = 1, E|‖Sx‖₂² − 1|^ℓ ≤ ε^ℓ·δ. The expectation is a lower Lebesgue integral in [0, ∞], so a
  non-integrable quantity cannot satisfy the bound vacuously.
* ‖·‖_F is written out as the square root of the sum of squared entries.
* `S` is measurable entrywise (Mathlib has no measurable-space instance on `Matrix`).
* Theorem 13 keeps the survey's ranges ε, δ ∈ (0, 1/2) and ℓ ≥ 2 (real).
* Theorem 14 uses the sparse embedding of the survey's §2.1 with the same encoding as our
  Theorem 9: `h` pairwise independent and uniform, `σ` ±1 and 4-wise independent, `h` independent
  of `σ`. "At least 2/(ε²δ) rows" is `2/(ε²δ) ≤ r`.
-/

open MeasureTheory ProbabilityTheory

/-- The sketch of a vector, as in our Theorem 9 file. -/
def sketch {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (v : Fin n → ℝ) : Fin r → ℝ :=
  fun j => ∑ i, if h i = j then σ i * v i else 0

/-- Definition 12: the (ε, δ, ℓ)-JL moment property. -/
def JLMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k d : ℕ}
    (S : Ω → Matrix (Fin k) (Fin d) ℝ) (ε δ ℓ : ℝ) : Prop :=
  ∀ x : Fin d → ℝ, ∑ i, x i ^ 2 = 1 →
    ∫⁻ ω, ENNReal.ofReal (|∑ j, ((S ω).mulVec x j) ^ 2 - 1| ^ ℓ) ∂μ ≤ ENNReal.ofReal (ε ^ ℓ * δ)

/-- Frobenius norm. -/
noncomputable def frob {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ a, ∑ b, M a b ^ 2)

/-- The CountSketch matrix of `h` and `σ`: entry `(j, i)` is `σ i` if `h i = j`, else 0. -/
def countSketch {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  fun j i => if h i = j then σ i else 0

namespace MathProofLib.T14

open MeasureTheory ProbabilityTheory


/-! ## Theorem 14 -/

/-- Step 1: the CountSketch matrix applied to `x` is the sketch of `x`. -/
theorem countSketch_mulVec {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (x : Fin n → ℝ) :
    (countSketch h σ).mulVec x = sketch h σ x := by
  funext j
  simp only [Matrix.mulVec, dotProduct, countSketch, sketch, ite_mul, zero_mul]

/-- A uniform bound on a sketch coordinate. -/
theorem sketch_abs_le {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (x : Fin n → ℝ) (j : Fin r) : |sketch h σ x j| ≤ ∑ i, |x i| := by
  unfold sketch
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · have hsi : |σ i| = 1 := by rcases hσ i with h' | h' <;> simp [h']
    rw [abs_mul, hsi, one_mul]
  · simp only [abs_zero]; exact abs_nonneg _

/-- Theorem 14. -/
theorem woodruff_theorem14 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n r : ℕ} (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 2 / (ε ^ 2 * δ) ≤ r)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    JLMoment μ (fun ω => countSketch (h ω) (σ ω)) ε δ 2 := by
  intro x hx
  have hεδ : 0 < ε ^ 2 * δ := mul_pos (pow_pos hε 2) hδ
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (div_pos two_pos hεδ) hr
  have hr0 : 0 < r := by exact_mod_cast hrpos
  have hJ := jl_moment μ hr0 x h σ hmeas σmeas hpair σsign σfour hσind
  rw [hx] at hJ
  simp only [countSketch_mulVec, Real.rpow_two, sq_abs]
  -- integrability: measurable and bounded
  have hhi : ∀ i, Measurable fun ω => h ω i := fun i => (measurable_pi_apply i).comp hmeas
  have hσi : ∀ i, Measurable fun ω => σ ω i := fun i => (measurable_pi_apply i).comp σmeas
  have hsk : ∀ j, Measurable fun ω => sketch (h ω) (σ ω) x j := by
    intro j
    unfold sketch
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (measurableSet_eq_fun (hhi i) measurable_const)
      ((hσi i).mul_const _) measurable_const
  have hXm : Measurable fun ω => (∑ j, sketch (h ω) (σ ω) x j ^ 2 - 1) ^ 2 := by
    refine Measurable.pow_const (Measurable.sub_const ?_ _) 2
    exact Finset.measurable_sum _ fun j _ => (hsk j).pow_const 2
  set M : ℝ := ∑ i, |x i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hbound : ∀ ω, ‖(∑ j, sketch (h ω) (σ ω) x j ^ 2 - 1) ^ 2‖ ≤ ((r : ℝ) * M ^ 2 + 1) ^ 2 := by
    intro ω
    have hS0 : 0 ≤ ∑ j, sketch (h ω) (σ ω) x j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hS1 : ∑ j, sketch (h ω) (σ ω) x j ^ 2 ≤ (r : ℝ) * M ^ 2 := by
      have : ∀ j, sketch (h ω) (σ ω) x j ^ 2 ≤ M ^ 2 := by
        intro j
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (sketch_abs_le (h ω) (σ ω) (σsign ω) x j) 2
      refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hA : |∑ j, sketch (h ω) (σ ω) x j ^ 2 - 1| ≤ (r : ℝ) * M ^ 2 + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg M, hrpos.le]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hint : Integrable (fun ω => (∑ j, sketch (h ω) (σ ω) x j ^ 2 - 1) ^ 2) μ :=
    Integrable.of_bound hXm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (hJ.trans ?_)
  rw [one_pow, mul_one, div_le_iff₀ hrpos]
  rw [div_le_iff₀ hεδ] at hr
  linarith

end MathProofLib.T14

/-- Theorem 14. -/
theorem woodruff_theorem14 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n r : ℕ} (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 2 / (ε ^ 2 * δ) ≤ r)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    JLMoment μ (fun ω => countSketch (h ω) (σ ω)) ε δ 2 := by
  exact MathProofLib.T14.woodruff_theorem14 μ ε δ hε hδ hr h σ hmeas σmeas hpair σsign σfour hσind
