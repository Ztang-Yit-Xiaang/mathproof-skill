import Mathlib
import MathProofLib.Modular
import MathProofLib.Frame

/-!
Woodruff, "Sketching as a Tool for Numerical Linear Algebra" (arXiv 1411.4357), Theorem 23, with
Definition 20 (the ℓ2-regression problem). The proof is our own; the layers it uses are in the shared library (`MathProofLib`).

Survey text: "If S is a sparse subspace embedding with O(d²/ε) rows, then with probability .99, the
solution min_{x'} ‖SAx' − Sb‖₂ = (1 ± ε) min_x ‖Ax − b‖₂."

Encoding.
* Reading: as in Definition 20, the sketched solution x' (any minimizer of ‖S(Ax' − b)‖) is a
  (1 + ε)-approximate solution of the original problem: ‖Ax' − b‖ ≤ (1 + ε)‖Ax − b‖ for all x.
  The lower side of "(1 ± ε)" holds trivially for a cost. The other literal reading, that the
  sketched optimal value is within (1 ± ε) of the true one, is false with O(d²/ε) rows, since
  ‖Sw‖² for the residual w fluctuates by about √ε; we do not encode it.
* "For every minimizer x'" is stated, which covers non-unique minimizers.
* S is the sparse embedding (CountSketch) matrix of §2.1, encoded exactly as in our Theorem 9
  file: `h` pairwise independent and uniform, `σ` ±1 and 4-wise independent, `h` independent of
  `σ` (our assumption, as for Theorem 9).
* ε ∈ (0, 1), as in Definition 20 with ε > 0. O(d²/ε) is made explicit as r ≥ 3200·d²/ε, which is
  a stronger claim than the O(·) form.
-/

open MeasureTheory ProbabilityTheory

/-- The sketch of a vector: bucket `j` collects `σ i * v i` over the coordinates `i` hashed to `j`. -/
def sketch {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (v : Fin n → ℝ) : Fin r → ℝ :=
  fun j => ∑ i, if h i = j then σ i * v i else 0

namespace MathProofLib.T23

open MeasureTheory ProbabilityTheory


/-! ## New lemmas for Theorem 23 -/

/-- The sketch is linear in the vector. -/
theorem sketch_lin {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (α β : ℝ) (u v : Fin n → ℝ)
    (j : Fin r) :
    sketch h σ (fun i => α * u i + β * v i) j = α * sketch h σ u j + β * sketch h σ v j := by
  unfold sketch
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The sketch commutes with division by a scalar. -/
theorem sketch_div {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (v : Fin n → ℝ) (c : ℝ)
    (j : Fin r) : sketch h σ (fun i => v i / c) j = sketch h σ v j / c := by
  unfold sketch
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- The sketch of `U t` is the combination of the sketches of the columns of `U`. -/
theorem sketch_mulVec {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (t : Fin k → ℝ) (j : Fin r) :
    sketch h σ (U.mulVec t) j = ∑ a, t a * sketch h σ (fun i => U i a) j := by
  have hv : ∀ i, U.mulVec t i = ∑ a, U i a * t a := fun i => rfl
  unfold sketch
  simp only [hv, Finset.mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun a _ => by ring
  · simp

/-- Inner product of a sketched `U t` with a sketched `w`, column by column. -/
theorem sketch_inner_mulVec {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (t : Fin k → ℝ) (w : Fin n → ℝ) :
    ∑ j, sketch h σ (U.mulVec t) j * sketch h σ w j =
      ∑ a, t a * ∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j := by
  simp only [sketch_mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The residual of the projection onto the columns of `U` is orthogonal to them. -/
theorem proj_orth {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (b : Fin n → ℝ) (a : Fin k) :
    ∑ i, U i a * (b i - U.mulVec (U.transpose.mulVec b) i) = 0 := by
  have h0 : U.transpose.mulVec (b - U.mulVec (U.transpose.mulVec b)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, sub_self]
  exact congrFun h0 a

/-- Pythagoras for `U s - w` with `w` orthogonal to the columns of `U`. -/
theorem orth_split {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (w : Fin n → ℝ) (hUw : ∀ a, ∑ i, U i a * w i = 0) (s : Fin k → ℝ) :
    ∑ i, (U.mulVec s i - w i) ^ 2 = ∑ a, s a ^ 2 + ∑ i, w i ^ 2 := by
  have hv : ∀ i, U.mulVec s i = ∑ a, U i a * s a := fun i => rfl
  have hcross : ∑ i, U.mulVec s i * w i = 0 := by
    simp only [hv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ i, U i a * s a * w i = s a * ∑ i, U i a * w i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hUw a, mul_zero]
  have e : ∀ i, (U.mulVec s i - w i) ^ 2
      = U.mulVec s i ^ 2 - 2 * (U.mulVec s i * w i) + w i ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hcross, H_norm U hU s]
  ring

/-- A quadratic `l ↦ l²a − 2lB + c` minimized at `l = 1` has `a ≤ B`. -/
theorem quad_le {a B c : ℝ} (ha : 0 ≤ a)
    (hq : ∀ l : ℝ, 1 ^ 2 * a - 2 * 1 * B + c ≤ l ^ 2 * a - 2 * l * B + c) : a ≤ B := by
  rcases ha.eq_or_lt with h0 | hpos
  · have h1 := hq 0
    rw [← h0] at h1 ⊢
    nlinarith
  · have hl : B = B / a * a := (div_mul_cancel₀ B hpos.ne').symm
    have h2 := hq (B / a)
    generalize B / a = l at hl h2
    subst hl
    have h3 : a * (l - 1) ^ 2 ≤ 0 := by nlinarith
    have h4 : (l - 1) ^ 2 ≤ 0 := by
      by_contra hc
      nlinarith [mul_pos hpos (not_le.mp hc)]
    have h5 : l - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h4 (sq_nonneg _))
    rw [show l = 1 by linarith, one_mul]

/-- Deterministic core: a sketched minimizer has a small component `t` in the column space. -/
theorem det_bound {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1) (w : Fin n → ℝ) (t : Fin k → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hamm : ∑ a, ∑ c, ammErr h σ U a c ^ 2 ≤ (1 / 2 : ℝ) ^ 2)
    (hg : ∑ a, (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) ^ 2 ≤
      ε / 4 * ∑ i, w i ^ 2)
    (hmin : ∀ l : ℝ, ∑ j, (sketch h σ (fun i => 1 * U.mulVec t i + (-1) * w i) j) ^ 2 ≤
      ∑ j, (sketch h σ (fun i => l * U.mulVec t i + (-1) * w i) j) ^ 2) :
    ∑ a, t a ^ 2 ≤ ε * ∑ i, w i ^ 2 := by
  have hF : ∀ l : ℝ, ∑ j, (sketch h σ (fun i => l * U.mulVec t i + (-1) * w i) j) ^ 2
      = l ^ 2 * (∑ j, sketch h σ (U.mulVec t) j ^ 2)
        - 2 * l * (∑ j, sketch h σ (U.mulVec t) j * sketch h σ w j)
        + ∑ j, sketch h σ w j ^ 2 := by
    intro l
    simp only [sketch_lin]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : 0 ≤ ∑ j, sketch h σ (U.mulVec t) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hab := quad_le hnn (B := ∑ j, sketch h σ (U.mulVec t) j * sketch h σ w j)
    (c := ∑ j, sketch h σ w j ^ 2) (fun l => by
      have := hmin l
      rw [hF 1, hF l] at this
      exact this)
  have hemb := (embedding_of_small_amm h σ hσ U hU (1 / 2) (by norm_num) hamm t).1
  rw [H_norm U hU t] at hemb
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t
    (fun a => ∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j)
  rw [← sketch_inner_mulVec] at hCS
  have hT : 0 ≤ ∑ a, t a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hW : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  generalize ∑ j, sketch h σ (U.mulVec t) j * sketch h σ w j = BB at hab hCS
  generalize ∑ j, sketch h σ (U.mulVec t) j ^ 2 = AA at hab hemb
  generalize ∑ a, (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) ^ 2 = G at hg hCS
  generalize ∑ a, t a ^ 2 = T at hemb hCS hT ⊢
  generalize ∑ i, w i ^ 2 = W at hg hW ⊢
  have h1 : T / 2 ≤ BB := by linarith
  have h2 : (T / 2) ^ 2 ≤ BB ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h4 := mul_le_mul_of_nonneg_left hg hT
  have h3 : T * T ≤ T * (ε * W) := by nlinarith
  rcases hT.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hε.le hW
  · exact le_of_mul_le_mul_left h3 hpos

/-- The deterministic theorem: on the good event, every sketched minimizer is `(1+ε)`-optimal. -/
theorem main_det {n r d k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (A : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (hAU : ∀ x, ∃ z, A.mulVec x = U.mulVec z) (hUA : ∀ z, ∃ x, A.mulVec x = U.mulVec z)
    (b : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hamm : ∑ a, ∑ c, ammErr h σ U a c ^ 2 ≤ (1 / 2 : ℝ) ^ 2)
    (w : Fin n → ℝ) (hw : ∀ i, w i = b i - U.mulVec (U.transpose.mulVec b) i)
    (hg : ∑ a, (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) ^ 2 ≤
      ε / 4 * ∑ i, w i ^ 2) :
    ∀ x' : Fin d → ℝ,
      (∀ z : Fin d → ℝ, ∑ j, (sketch h σ (fun i => A.mulVec x' i - b i) j) ^ 2 ≤
        ∑ j, (sketch h σ (fun i => A.mulVec z i - b i) j) ^ 2) →
      ∀ x : Fin d → ℝ, Real.sqrt (∑ i, (A.mulVec x' i - b i) ^ 2) ≤
        (1 + ε) * Real.sqrt (∑ i, (A.mulVec x i - b i) ^ 2) := by
  intro x' hx' x
  have hUw : ∀ a, ∑ i, U i a * w i = 0 := fun a => by
    simp only [hw]; exact proj_orth U hU b a
  have hbw : ∀ i, b i = U.mulVec (U.transpose.mulVec b) i + w i := fun i => by
    rw [hw i]; ring
  obtain ⟨z', hz'⟩ := hAU x'
  obtain ⟨t, ht⟩ : ∃ t : Fin k → ℝ, t = z' - U.transpose.mulVec b := ⟨_, rfl⟩
  have hUt : ∀ i, U.mulVec z' i = U.mulVec t i + U.mulVec (U.transpose.mulVec b) i := fun i => by
    rw [ht, Matrix.mulVec_sub, Pi.sub_apply]; ring
  have hmin : ∀ l : ℝ, ∑ j, (sketch h σ (fun i => 1 * U.mulVec t i + (-1) * w i) j) ^ 2 ≤
      ∑ j, (sketch h σ (fun i => l * U.mulVec t i + (-1) * w i) j) ^ 2 := by
    intro l
    obtain ⟨xl, hxl⟩ := hUA (U.transpose.mulVec b + l • t)
    have e1 : (fun i => A.mulVec x' i - b i) = fun i => 1 * U.mulVec t i + (-1) * w i := by
      funext i; rw [hz', hUt i, hbw i]; ring
    have e2 : (fun i => A.mulVec xl i - b i) = fun i => l * U.mulVec t i + (-1) * w i := by
      funext i
      rw [hxl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hbw i]
      ring
    have := hx' xl
    rwa [e1, e2] at this
  have hT := det_bound h σ hσ U hU w t ε hε hamm hg hmin
  have e' : ∑ i, (A.mulVec x' i - b i) ^ 2 = ∑ a, t a ^ 2 + ∑ i, w i ^ 2 := by
    rw [← orth_split U hU w hUw t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz', hUt i, hbw i]; ring
  obtain ⟨z, hz⟩ := hAU x
  have e : ∑ i, (A.mulVec x i - b i) ^ 2
      = ∑ a, (z - U.transpose.mulVec b) a ^ 2 + ∑ i, w i ^ 2 := by
    rw [← orth_split U hU w hUw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz, Matrix.mulVec_sub, Pi.sub_apply, hbw i]; ring
  have hW : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hZ : 0 ≤ ∑ a, (z - U.transpose.mulVec b) a ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [e', e]
  have key : ∑ a, t a ^ 2 + ∑ i, w i ^ 2 ≤
      ((1 + ε) * Real.sqrt (∑ a, (z - U.transpose.mulVec b) a ^ 2 + ∑ i, w i ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (1 + ε)) hZ, mul_nonneg (sq_nonneg ε) hW,
      mul_nonneg hε.le hW]
  calc Real.sqrt (∑ a, t a ^ 2 + ∑ i, w i ^ 2)
      ≤ Real.sqrt (((1 + ε) * Real.sqrt (∑ a, (z - U.transpose.mulVec b) a ^ 2
          + ∑ i, w i ^ 2)) ^ 2) := Real.sqrt_le_sqrt key
    _ = _ := Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))

/-- The `U`-block and the last column of the AMM error of the augmented matrix `V`. -/
theorem amm_block {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (hVU : ∀ i a, V i (Fin.castSucc a) = U i a) :
    ∑ a, ∑ c, ammErr h σ U a c ^ 2 ≤ ∑ a, ∑ c, ammErr h σ V a c ^ 2 ∧
    ∑ a, ammErr h σ V (Fin.castSucc a) (Fin.last k) ^ 2 ≤ ∑ a, ∑ c, ammErr h σ V a c ^ 2 := by
  have he : ∀ a c, ammErr h σ V (Fin.castSucc a) (Fin.castSucc c) = ammErr h σ U a c := by
    intro a c; simp only [ammErr, hVU]
  have hR : ∑ a, ∑ c, ammErr h σ V a c ^ 2 = ∑ a, (∑ c, ammErr h σ U a c ^ 2
      + ammErr h σ V (Fin.castSucc a) (Fin.last k) ^ 2)
      + ∑ c, ammErr h σ V (Fin.last k) c ^ 2 := by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [he]
  have h1 : 0 ≤ ∑ a, ammErr h σ V (Fin.castSucc a) (Fin.last k) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : 0 ≤ ∑ c, ammErr h σ V (Fin.last k) c ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h3 : 0 ≤ ∑ a, ∑ c, ammErr h σ U a c ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => sq_nonneg _
  rw [hR, Finset.sum_add_distrib]
  constructor <;> linarith

/-- The last column of `V` controls the sketched inner products of the columns of `U` with `w`. -/
theorem g_bound {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (w : Fin n → ℝ)
    (hVU : ∀ i a, V i (Fin.castSucc a) = U i a)
    (hVw : ∀ i, V i (Fin.last k) = w i / Real.sqrt (∑ i, w i ^ 2))
    (hUw : ∀ a, ∑ i, U i a * w i = 0) (η : ℝ)
    (hη : ∑ a, ammErr h σ V (Fin.castSucc a) (Fin.last k) ^ 2 ≤ η) :
    ∑ a, (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) ^ 2 ≤ η * ∑ i, w i ^ 2 := by
  have he : ∀ a, ammErr h σ V (Fin.castSucc a) (Fin.last k)
      = (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) / Real.sqrt (∑ i, w i ^ 2) := by
    intro a
    have h0 : ∑ i, U i a * (w i / Real.sqrt (∑ i, w i ^ 2)) = 0 := by
      rw [show ∑ i, U i a * (w i / Real.sqrt (∑ i, w i ^ 2))
          = (∑ i, U i a * w i) / Real.sqrt (∑ i, w i ^ 2) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring, hUw a, zero_div]
    simp only [ammErr, hVU, hVw, sketch_div, h0, sub_zero]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [he] at hη
  have hWnn : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hW : ∑ i, w i ^ 2 = 0
  · have hw0 : ∀ i, w i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp hW i
        (Finset.mem_univ _)
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hs0 : ∀ j, sketch h σ w j = 0 := fun j => by simp [sketch, hw0]
    simp [hs0, hW]
  · have hs2 : Real.sqrt (∑ i, w i ^ 2) ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt hWnn
    have key : ∀ a, (∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j) ^ 2
        = ((∑ j, sketch h σ (fun i => U i a) j * sketch h σ w j)
          / Real.sqrt (∑ i, w i ^ 2)) ^ 2 * ∑ i, w i ^ 2 := fun a => by
      rw [div_pow, hs2, div_mul_cancel₀ _ hW]
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hη hWnn

/-- Frobenius norm of the augmented matrix. -/
theorem frob_V {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (V : Matrix (Fin n) (Fin (k + 1)) ℝ) (w : Fin n → ℝ)
    (hVU : ∀ i a, V i (Fin.castSucc a) = U i a)
    (hVw : ∀ i, V i (Fin.last k) = w i / Real.sqrt (∑ i, w i ^ 2)) :
    ∑ i, ∑ a, V i a ^ 2 ≤ k + 1 := by
  simp only [Fin.sum_univ_castSucc, hVU, hVw]
  rw [Finset.sum_add_distrib, (L4 U hU).1]
  have : ∑ i, (w i / Real.sqrt (∑ i, w i ^ 2)) ^ 2 ≤ 1 := by
    simp only [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact div_self_le_one _
  linarith

theorem woodruff_theorem23 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 3200 * (d : ℝ) ^ 2 / ε ≤ r)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.99 ≤ μ {ω | ∀ x' : Fin d → ℝ,
      (∀ z : Fin d → ℝ, ∑ j, (sketch (h ω) (σ ω) (fun i => A.mulVec x' i - b i) j) ^ 2 ≤
        ∑ j, (sketch (h ω) (σ ω) (fun i => A.mulVec z i - b i) j) ^ 2) →
      ∀ x : Fin d → ℝ, Real.sqrt (∑ i, (A.mulVec x' i - b i) ^ 2) ≤
        (1 + ε) * Real.sqrt (∑ i, (A.mulVec x i - b i) ^ 2)} := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hA : ∀ x, A.mulVec x = 0 := fun x => by ext i; simp [Matrix.mulVec, dotProduct]
    calc ENNReal.ofReal 0.99 ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
      _ = μ Set.univ := measure_univ.symm
      _ ≤ _ := measure_mono fun ω _ => by
        simp only [Set.mem_setOf_eq]
        intro x' _ x
        rw [hA x', hA x]
        have := Real.sqrt_nonneg (∑ i, ((0 : Fin n → ℝ) i - b i) ^ 2)
        nlinarith
  obtain ⟨k, hk, U, hU, hAU, hUA⟩ := L5' A
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = fun i => b i - U.mulVec (U.transpose.mulVec b) i :=
    ⟨_, rfl⟩
  have hw' : ∀ i, w i = b i - U.mulVec (U.transpose.mulVec b) i := fun i => by rw [hw]
  have hUw : ∀ a, ∑ i, U i a * w i = 0 := fun a => by
    simp only [hw']; exact proj_orth U hU b a
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin n) (Fin (k + 1)) ℝ, V = Matrix.of fun i a =>
      Fin.snoc (α := fun _ => ℝ) (fun c => U i c) (w i / Real.sqrt (∑ i, w i ^ 2)) a := ⟨_, rfl⟩
  have hVU : ∀ i a, V i (Fin.castSucc a) = U i a := fun i a => by
    rw [hV]; simp [Fin.snoc_castSucc]
  have hVw : ∀ i, V i (Fin.last k) = w i / Real.sqrt (∑ i, w i ^ 2) := fun i => by
    rw [hV]; simp [Fin.snoc_last]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrε : 3200 * (d : ℝ) ^ 2 ≤ r * ε := by rwa [div_le_iff₀ hε] at hr
  have hr0 : (0 : ℝ) < r := by nlinarith [pow_pos hd' 2]
  have hrpos : 0 < r := by exact_mod_cast hr0
  have hη : 0 < Real.sqrt ε / 2 := div_pos (Real.sqrt_pos.mpr hε) two_pos
  have hη2 : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by
    rw [div_pow, Real.sq_sqrt hε.le]; norm_num
  have hS : μ {ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2} ≤ ENNReal.ofReal 0.01 := by
    have ht := amm_tail μ hrpos V h σ hmeas σmeas hpair σsign σfour hσind hη
    rw [hη2] at ht
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    have hFV := frob_V U hU V w hVU hVw
    have hF0 : 0 ≤ ∑ i, ∑ a, V i a ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hF2 : (∑ i, ∑ a, V i a ^ 2) ^ 2 ≤ (2 * d) ^ 2 :=
      pow_le_pow_left₀ hF0 (by linarith) 2
    rw [div_div, div_le_iff₀ (mul_pos hr0 (by linarith))]
    nlinarith
  refine le_trans ?_ (measure_mono
    (s := {ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2}ᶜ) ?_)
  · calc ENNReal.ofReal 0.99 = 1 - ENNReal.ofReal 0.01 := by
          rw [show (0.99 : ℝ) = 1 - 0.01 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
            ENNReal.ofReal_one]
      _ ≤ 1 - μ {ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2} := tsub_le_tsub_left hS 1
      _ ≤ μ {ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2}ᶜ := by
          rw [tsub_le_iff_left]
          calc (1 : ENNReal) = μ ({ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2} ∪
                {ω | ε / 4 ≤ ∑ a, ∑ c, ammErr (h ω) (σ ω) V a c ^ 2}ᶜ) := by
                rw [Set.union_compl_self, measure_univ]
            _ ≤ _ := measure_union_le _ _
  · intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
    rw [Set.mem_setOf_eq]
    obtain ⟨hb1, hb2⟩ := amm_block (h ω) (σ ω) U V hVU
    refine main_det (h ω) (σ ω) (σsign ω) A U hU hAU hUA b ε hε ?_ w hw' ?_
    · have : ε / 4 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    · exact g_bound (h ω) (σ ω) U V w hVU hVw hUw (ε / 4) (by linarith)

end MathProofLib.T23

theorem woodruff_theorem23 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hr : 3200 * (d : ℝ) ^ 2 / ε ≤ r)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.99 ≤ μ {ω | ∀ x' : Fin d → ℝ,
      (∀ z : Fin d → ℝ, ∑ j, (sketch (h ω) (σ ω) (fun i => A.mulVec x' i - b i) j) ^ 2 ≤
        ∑ j, (sketch (h ω) (σ ω) (fun i => A.mulVec z i - b i) j) ^ 2) →
      ∀ x : Fin d → ℝ, Real.sqrt (∑ i, (A.mulVec x' i - b i) ^ 2) ≤
        (1 + ε) * Real.sqrt (∑ i, (A.mulVec x i - b i) ^ 2)} := by
  exact MathProofLib.T23.woodruff_theorem23 μ A b ε hε hε1 hr h σ hmeas σmeas hpair σsign σfour hσind
