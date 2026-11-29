import Mathlib
import MathProofLib.Modular
import MathProofLib.LS
import MathProofLib.Frame

/-!
Woodruff, "Sketching as a Tool for Numerical Linear Algebra" (arXiv 1411.4357), §4.1, Theorem 47.
The proof is our own; the layers it uses are in the shared library (`MathProofLib`).

Survey text: "Now let R be a (1 + O(ε))-approximate ℓ2-subspace embedding for the row space of SA,
where S is as in Lemma 45. Then ‖AR(SAR)†SA − A‖_F² ≤ (1 + ε)‖A − A_k‖_F². Furthermore,
‖[ARU]_k Uᵀ(SAR)†SA − A‖_F² ≤ (1 + ε)‖A − A_k‖_F², where UUᵀ = (SAR)†SAR is the projection
matrix onto the rowspace of SAR."

Encoding, with each departure recorded.
* "S is as in Lemma 45": S is a fixed matrix for which the conclusion of our Lemma 45 holds
  (`hS`): some X₀·(SA) of rank ≤ k is within (1 + 23ε) of every rank-≤k B. The randomness of S is
  Lemma 45's; this statement is about R given such an S.
* R is random (R : Ω → d×t). The survey's hypothesis, a (1 ± ε) subspace embedding for the row
  space of SA, is `hSE` (failure probability ≤ 1/10).
* Repair: an embedding of the row space of SA alone does NOT suffice: R can be an exact isometry
  on that row space while mixing in the residual directions, so the error is unbounded. We add the approximate
  matrix product property that oblivious sketches (such as CountSketch, used for R in the survey's
  algorithm) also have, `hAMM`, at accuracy ε/√m (m = rows of S).
  (Concretely, with k = 1: A = I₂, S = [1 0] satisfies `hS` since ‖A − A₁‖_F = 1, R = [1; c] is an
  exact isometry on span(e₁), and the unique minimizer X′ = [1; c] gives error √(1 + c²).)
* "AR(SAR)†" is read as "any minimizer X′ of ‖X·SAR − AR‖_F over all X" (AR(SAR)† is one), and
  "[ARU]_k Uᵀ(SAR)†" as "any minimizer over X with rank(X·SA) ≤ k". The latter is his matrix:
  X·SAR has rank ≤ k with rows in the row space of SAR, so Lemma 44 makes [ARU]_k Uᵀ the best
  such X·SAR, and his X attains it. This avoids pseudoinverses and the SVD in the statement.
  Existence of minimizers is not part of the claim.
* Norms are not squared; the factor (1 + ε) becomes the explicit 1 + 40ε (the survey rescales ε),
  with ε ≤ 1/10. Success probability 4/5 (two failure events of 1/10), unstated in the survey.
-/

open MeasureTheory

/-- Frobenius norm. -/
noncomputable def frob {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ a, ∑ b, M a b ^ 2)

/-- Euclidean norm of a vector. -/
noncomputable def vnorm {m : ℕ} (v : Fin m → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

namespace MathProofLib.Thm47

open MeasureTheory
open MathProofLib.Frame
open MathProofLib.LS (frob_sq_U)

namespace T47

/-! ## Squared Frobenius norm and inner product -/
/-- Cauchy–Schwarz for the Frobenius inner product. -/
theorem cs2 {k d : ℕ} (X Y : Matrix (Fin k) (Fin d) ℝ) : ip X Y ^ 2 ≤ fs X * fs Y := by
  unfold ip fs
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ## Step 1: a frame for the column space of N -/

/-- An orthonormal U whose column space is exactly the column space of N. -/
theorem frame {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) :
    ∃ j ≤ m, ∃ U : Matrix (Fin d) (Fin j) ℝ, U.transpose * U = 1 ∧
      (∀ y, ∃ z, N.mulVec y = U.mulVec z) ∧ (∀ z, ∃ y, U.mulVec z = N.mulVec y) := by
  obtain ⟨j, hj, U, hU, h1, h2⟩ := L5' N
  exact ⟨j, hj, U, hU, h1, fun z => (h2 z).imp fun _ hy => hy.symm⟩

/-- If every column of N is in the column space of an orthonormal U, then UUᵀN = N. -/
theorem proj_fix {d m j : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (U : Matrix (Fin d) (Fin j) ℝ)
    (hU : U.transpose * U = 1) (h : ∀ y, ∃ z, N.mulVec y = U.mulVec z) :
    U * U.transpose * N = N := by
  ext i c
  obtain ⟨z, hz⟩ := h (Pi.single c 1)
  have hcol : ∀ M : Matrix (Fin d) (Fin m) ℝ, M.mulVec (Pi.single c 1) i = M i c := fun M => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol (U * U.transpose * N), ← hcol N, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-! ## Step 3: bounds on the sketched cost -/

/-- Column-wise embedding bounds on a matrix product. -/
theorem col_bounds {t j n : ℕ} (Mt : Matrix (Fin t) (Fin j) ℝ) (lo hi : ℝ) (hlo : 0 ≤ lo)
    (h : ∀ z, lo * vnorm z ≤ vnorm (Mt.mulVec z) ∧ vnorm (Mt.mulVec z) ≤ hi * vnorm z)
    (T : Matrix (Fin j) (Fin n) ℝ) :
    lo ^ 2 * fs T ≤ fs (Mt * T) ∧ fs (Mt * T) ≤ hi ^ 2 * fs T := by
  have hv : ∀ z : Fin j → ℝ, lo ^ 2 * ∑ a, z a ^ 2 ≤ ∑ i, (Mt.mulVec z i) ^ 2 ∧
      ∑ i, (Mt.mulVec z i) ^ 2 ≤ hi ^ 2 * ∑ a, z a ^ 2 := by
    intro z
    obtain ⟨h1, h2⟩ := h z
    have hz0 : 0 ≤ ∑ a, z a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm0 : 0 ≤ ∑ i, (Mt.mulVec z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold vnorm at h1 h2
    constructor
    · have := pow_le_pow_left₀ (mul_nonneg hlo (Real.sqrt_nonneg _)) h1 2
      rwa [mul_pow, Real.sq_sqrt hz0, Real.sq_sqrt hm0] at this
    · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [mul_pow, Real.sq_sqrt hz0, Real.sq_sqrt hm0] at this
  have hc : ∀ i b, (Mt * T) i b = Mt.mulVec (fun a => T a b) i := fun i b => rfl
  have eT : fs T = ∑ b, ∑ a, T a b ^ 2 := Finset.sum_comm
  have eM : fs (Mt * T) = ∑ b, ∑ i, (Mt.mulVec (fun a => T a b) i) ^ 2 := by
    unfold fs; simp only [hc]; exact Finset.sum_comm
  rw [eT, eM, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun b _ => (hv _).1, Finset.sum_le_sum fun b _ => (hv _).2⟩

/-- 2|x| ≤ ε(a + e) from x² ≤ ε²·e·a. -/
theorem two_abs_le {x a e ε : ℝ} (_ha : 0 ≤ a) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (h : x ^ 2 ≤ ε ^ 2 * e * a) : -(ε * (a + e)) ≤ 2 * x ∧ 2 * x ≤ ε * (a + e) := by
  have h1 : (2 * x) ^ 2 ≤ (ε * (a + e)) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (a - e))]
  exact abs_le_of_sq_le_sq' h1 (by positivity)

/-- Final arithmetic of the comparison. -/
theorem arith {a b e ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10)
    (h : (1 - ε) ^ 2 * a - ε * (a + e) ≤ (1 + ε) ^ 2 * b + ε * (b + e)) :
    a + e ≤ (1 + 5 * ε) ^ 2 * (b + e) := by
  set c := 1 - 3 * ε + ε ^ 2 with hc
  set P := 1 + 3 * ε + ε ^ 2 with hP
  have hc0 : 0 < c := by nlinarith
  have h1 : c * (a + e) ≤ P * (b + e) := by nlinarith [mul_nonneg hε.le he]
  have h2 : P ≤ (1 + 5 * ε) ^ 2 * c := by
    nlinarith [mul_pos hε hε, mul_pos (mul_pos hε hε) hε, mul_pos (mul_pos hε hε) (mul_pos hε hε)]
  have h3 : c * (a + e) ≤ c * ((1 + 5 * ε) ^ 2 * (b + e)) := by
    calc c * (a + e) ≤ P * (b + e) := h1
      _ ≤ (1 + 5 * ε) ^ 2 * c * (b + e) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c * ((1 + 5 * ε) ^ 2 * (b + e)) := by ring
  exact le_of_mul_le_mul_left h3 hc0

/-! ## Step 4: the deterministic comparison -/

/-- A sketched minimizer loses at most a factor (1 + 5ε)² in squared cost. -/
theorem core {d j t n : ℕ} (U : Matrix (Fin d) (Fin j) ℝ) (hU : U.transpose * U = 1)
    (G : Matrix (Fin t) (Fin d) ℝ) (E : Matrix (Fin d) (Fin n) ℝ) (hUE : U.transpose * E = 0)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hemb : ∀ z, (1 - ε) * vnorm z ≤ vnorm ((G * U).mulVec z) ∧
      vnorm ((G * U).mulVec z) ≤ (1 + ε) * vnorm z)
    (hamm : frob (U.transpose * G.transpose * G * E - U.transpose * E) ≤ ε * frob E)
    (T T' : Matrix (Fin j) (Fin n) ℝ)
    (hmin : fs (G * (U * T' - E)) ≤ fs (G * (U * T - E))) :
    fs (U * T' - E) ≤ (1 + 5 * ε) ^ 2 * fs (U * T - E) := by
  set K := U.transpose * G.transpose * G * E - U.transpose * E with hKdef
  have hKfs : fs K ≤ ε ^ 2 * fs E := by
    have h0 : 0 ≤ frob K := Real.sqrt_nonneg _
    have := pow_le_pow_left₀ h0 hamm 2
    rwa [mul_pow, frob_eq, frob_eq, Real.sq_sqrt (fs_nonneg _), Real.sq_sqrt (fs_nonneg _)] at this
  -- the cross term
  have cross : ∀ T0 : Matrix (Fin j) (Fin n) ℝ, ip (G * U * T0) (G * E) ^ 2 ≤ ε ^ 2 * fs E * fs T0 := by
    intro T0
    have h1 : ip (G * U * T0) (G * E) = ip ((G * U).transpose * (G * E)) T0 := by
      unfold ip
      rw [← ip_mul (G * E) (G * U) T0]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h2 : (G * U).transpose * (G * E) = K := by
      rw [hKdef, hUE, sub_zero, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
    exact (cs2 _ _).trans (mul_le_mul_of_nonneg_right hKfs (fs_nonneg _))
  have eS : ∀ T0 : Matrix (Fin j) (Fin n) ℝ,
      fs (G * (U * T0 - E)) = fs (G * U * T0) - 2 * ip (G * U * T0) (G * E) + fs (G * E) := by
    intro T0; rw [Matrix.mul_sub, ← Matrix.mul_assoc, fs_sub]
  have eP : ∀ T0 : Matrix (Fin j) (Fin n) ℝ, fs (U * T0 - E) = fs E + fs T0 := by
    intro T0; rw [fs_sub_comm]; exact pythag U hU E hUE T0
  obtain ⟨hlo, -⟩ := col_bounds (G * U) (1 - ε) (1 + ε) (by linarith) hemb T'
  obtain ⟨-, hhi⟩ := col_bounds (G * U) (1 - ε) (1 + ε) (by linarith) hemb T
  have hx := two_abs_le (fs_nonneg T') (fs_nonneg E) hε.le (cross T')
  have hy := two_abs_le (fs_nonneg T) (fs_nonneg E) hε.le (cross T)
  rw [eS, eS] at hmin
  have key : (1 - ε) ^ 2 * fs T' - ε * (fs T' + fs E) ≤ (1 + ε) ^ 2 * fs T + ε * (fs T + fs E) := by
    linarith [hx.2, hy.1]
  have := arith (fs_nonneg T') (fs_nonneg T) (fs_nonneg E) hε hε1 key
  rw [eP, eP]
  linarith

/-- Transposed form of the true and sketched costs. -/
theorem det {n d m t j : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin d) (Fin t) ℝ) (U : Matrix (Fin d) (Fin j) ℝ) (hU : U.transpose * U = 1)
    (hUN : U * U.transpose * M.transpose = M.transpose)
    (hsurj : ∀ z, ∃ y, U.mulVec z = M.transpose.mulVec y)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hSE : ∀ y : Fin m → ℝ, (1 - ε) * vnorm (Matrix.vecMul y M) ≤ vnorm (Matrix.vecMul y (M * R)) ∧
        vnorm (Matrix.vecMul y (M * R)) ≤ (1 + ε) * vnorm (Matrix.vecMul y M))
    (hamm : frob (U.transpose * R * R.transpose * (A.transpose - U * U.transpose * A.transpose) -
        U.transpose * (A.transpose - U * U.transpose * A.transpose)) ≤
        ε * frob (A.transpose - U * U.transpose * A.transpose))
    (X' X : Matrix (Fin n) (Fin m) ℝ) (hmin : frob (X' * M * R - A * R) ≤ frob (X * M * R - A * R)) :
    frob (X' * M - A) ≤ (1 + 5 * ε) * frob (X * M - A) := by
  set E := A.transpose - U * U.transpose * A.transpose with hE
  have hUE : U.transpose * E = 0 := by
    rw [hE]; simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hsplit : ∀ Y : Matrix (Fin n) (Fin m) ℝ, (Y * M - A).transpose =
      U * (U.transpose * M.transpose * Y.transpose - U.transpose * A.transpose) - E := by
    intro Y
    have h1 : U * (U.transpose * M.transpose * Y.transpose) = M.transpose * Y.transpose := by
      simp only [← Matrix.mul_assoc, hUN]
    have h2 : U * (U.transpose * A.transpose) = U * U.transpose * A.transpose :=
      (Matrix.mul_assoc _ _ _).symm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub, h1, h2, hE]
    abel
  have hsk : ∀ Y : Matrix (Fin n) (Fin m) ℝ, (Y * M * R - A * R).transpose =
      R.transpose * (U * (U.transpose * M.transpose * Y.transpose - U.transpose * A.transpose) - E) := by
    intro Y
    rw [← hsplit, ← Matrix.transpose_mul, Matrix.sub_mul]
  have hemb : ∀ z, (1 - ε) * vnorm z ≤ vnorm ((R.transpose * U).mulVec z) ∧
      vnorm ((R.transpose * U).mulVec z) ≤ (1 + ε) * vnorm z := by
    intro z
    obtain ⟨y, hy⟩ := hsurj z
    have hvz : vnorm z = vnorm (Matrix.vecMul y M) := by
      rw [← Matrix.mulVec_transpose, ← hy]; unfold vnorm; rw [H_norm U hU z]
    have hGz : (R.transpose * U).mulVec z = Matrix.vecMul y (M * R) := by
      rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
        Matrix.vecMul_vecMul]
    rw [hvz, hGz]
    exact hSE y
  have hamm' : frob (U.transpose * R.transpose.transpose * R.transpose * E - U.transpose * E) ≤
      ε * frob E := by
    rw [Matrix.transpose_transpose]; exact hamm
  have hmin' : fs (R.transpose * (U * (U.transpose * M.transpose * X'.transpose -
      U.transpose * A.transpose) - E)) ≤ fs (R.transpose * (U * (U.transpose * M.transpose *
      X.transpose - U.transpose * A.transpose) - E)) := by
    rw [← hsk, ← hsk, fs_transpose, fs_transpose]
    exact le_of_sqrt_le' (fs_nonneg _) (fs_nonneg _) hmin
  have hc := core U hU R.transpose E hUE ε hε hε1 hemb hamm' _ _ hmin'
  rw [← hsplit, ← hsplit, fs_transpose, fs_transpose] at hc
  rw [frob_eq, frob_eq]
  calc Real.sqrt (fs (X' * M - A)) ≤ Real.sqrt ((1 + 5 * ε) ^ 2 * fs (X * M - A)) :=
        Real.sqrt_le_sqrt hc
    _ = (1 + 5 * ε) * Real.sqrt (fs (X * M - A)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

end T47

open T47 in
theorem woodruff_theorem47 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d m t k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
    (R : Ω → Matrix (Fin d) (Fin t) ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hS : ∃ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k ∧
      ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
        frob (A - X * (S * A)) ≤ (1 + 23 * ε) * frob (A - B))
    (hSE : μ {ω | ∃ y : Fin m → ℝ,
      ¬ ((1 - ε) * vnorm (Matrix.vecMul y (S * A)) ≤ vnorm (Matrix.vecMul y (S * A * R ω)) ∧
        vnorm (Matrix.vecMul y (S * A * R ω)) ≤ (1 + ε) * vnorm (Matrix.vecMul y (S * A)))}
      ≤ ENNReal.ofReal (1 / 10))
    (hAMM : ∀ {p q : ℕ} (P : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix (Fin q) (Fin d) ℝ),
      μ {ω | ε / Real.sqrt m * frob P * frob Q <
        frob (P * R ω * (R ω).transpose * Q.transpose - P * Q.transpose)} ≤ ENNReal.ofReal (1 / 10)) :
    ENNReal.ofReal (4 / 5) ≤ μ {ω |
      (∀ X' : Matrix (Fin n) (Fin m) ℝ,
        (∀ X : Matrix (Fin n) (Fin m) ℝ,
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B)) ∧
      (∀ X' : Matrix (Fin n) (Fin m) ℝ, (X' * (S * A)).rank ≤ k →
        (∀ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k →
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B))} := by
  obtain ⟨j, hj, U, hU, h1, h2⟩ := frame (S * A).transpose
  have hUN := proj_fix _ U hU h1
  obtain ⟨X0, hX0r, hX0⟩ := hS
  set E := A.transpose - U * U.transpose * A.transpose with hE
  set Bad1 := {ω | ∃ y : Fin m → ℝ,
      ¬ ((1 - ε) * vnorm (Matrix.vecMul y (S * A)) ≤ vnorm (Matrix.vecMul y (S * A * R ω)) ∧
        vnorm (Matrix.vecMul y (S * A * R ω)) ≤ (1 + ε) * vnorm (Matrix.vecMul y (S * A)))} with hB1
  set Bad2 := {ω | ε / Real.sqrt m * frob U.transpose * frob E.transpose <
      frob (U.transpose * R ω * (R ω).transpose * E.transpose.transpose -
        U.transpose * E.transpose.transpose)} with hB2
  have hb1 : μ Bad1 ≤ ENNReal.ofReal (1 / 10) := hSE
  have hb2 : μ Bad2 ≤ ENNReal.ofReal (1 / 10) := hAMM U.transpose E.transpose
  -- the AMM constant: ε/√m · ‖Uᵀ‖_F ≤ ε
  have hconst : ε / Real.sqrt m * frob U.transpose ≤ ε := by
    have hfU : frob U.transpose = Real.sqrt j := by
      rw [frob_transpose]; unfold frob; rw [frob_sq_U U hU]
    rw [hfU]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [hε.le]
    · have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
      rw [div_mul_eq_mul_div, div_le_iff₀ hsm]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hj)) hε.le
  -- deterministic conclusion on the good event
  have hgood : (Bad1 ∪ Bad2)ᶜ ⊆ {ω |
      (∀ X' : Matrix (Fin n) (Fin m) ℝ,
        (∀ X : Matrix (Fin n) (Fin m) ℝ,
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B)) ∧
      (∀ X' : Matrix (Fin n) (Fin m) ℝ, (X' * (S * A)).rank ≤ k →
        (∀ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k →
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B))} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    obtain ⟨hω1, hω2⟩ := hω
    have hSEω : ∀ y : Fin m → ℝ,
        (1 - ε) * vnorm (Matrix.vecMul y (S * A)) ≤ vnorm (Matrix.vecMul y (S * A * R ω)) ∧
        vnorm (Matrix.vecMul y (S * A * R ω)) ≤ (1 + ε) * vnorm (Matrix.vecMul y (S * A)) := by
      intro y
      by_contra hc
      exact hω1 ⟨y, hc⟩
    have hamm : frob (U.transpose * R ω * (R ω).transpose * E - U.transpose * E) ≤ ε * frob E := by
      rw [hB2, Set.mem_setOf_eq] at hω2
      have h := not_lt.mp hω2
      simp only [Matrix.transpose_transpose] at h
      rw [frob_transpose E] at h
      exact h.trans (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _))
    have hdet := fun X' X hm => det (S * A) A (R ω) U hU hUN h2 ε hε hε1 hSEω hamm X' X hm
    have hfin : ∀ X' : Matrix (Fin n) (Fin m) ℝ,
        frob (X' * (S * A) - A) ≤ (1 + 5 * ε) * frob (X0 * (S * A) - A) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B) := by
      intro X' hX' B hB
      have hfB : 0 ≤ frob (A - B) := Real.sqrt_nonneg _
      calc frob (X' * (S * A) - A) ≤ (1 + 5 * ε) * frob (X0 * (S * A) - A) := hX'
        _ = (1 + 5 * ε) * frob (A - X0 * (S * A)) := by rw [frob_sub_comm]
        _ ≤ (1 + 5 * ε) * ((1 + 23 * ε) * frob (A - B)) :=
            mul_le_mul_of_nonneg_left (hX0 B hB) (by linarith)
        _ ≤ (1 + 40 * ε) * frob (A - B) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by nlinarith) hfB
    refine ⟨fun X' hmin => hfin X' (hdet X' X0 (hmin X0)),
      fun X' _ hmin => hfin X' (hdet X' X0 (hmin X0 hX0r))⟩
  -- union bound
  set Good := {ω |
      (∀ X' : Matrix (Fin n) (Fin m) ℝ,
        (∀ X : Matrix (Fin n) (Fin m) ℝ,
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B)) ∧
      (∀ X' : Matrix (Fin n) (Fin m) ℝ, (X' * (S * A)).rank ≤ k →
        (∀ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k →
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B))} with hGood
  have hone : (1 : ENNReal) ≤ μ Good + ENNReal.ofReal (1 / 5) := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (Good ∪ (Bad1 ∪ Bad2)) := measure_mono fun ω _ => by
          by_cases h : ω ∈ Bad1 ∪ Bad2
          · exact Or.inr h
          · exact Or.inl (hgood h)
      _ ≤ μ Good + (μ Bad1 + μ Bad2) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ μ Good + (ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10)) :=
          add_le_add le_rfl (add_le_add hb1 hb2)
      _ = μ Good + ENNReal.ofReal (1 / 5) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h45 : ENNReal.ofReal (4 / 5) + ENNReal.ofReal (1 / 5) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [← h45] at hone
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hone

end MathProofLib.Thm47

theorem woodruff_theorem47 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d m t k : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
    (R : Ω → Matrix (Fin d) (Fin t) ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hS : ∃ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k ∧
      ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
        frob (A - X * (S * A)) ≤ (1 + 23 * ε) * frob (A - B))
    (hSE : μ {ω | ∃ y : Fin m → ℝ,
      ¬ ((1 - ε) * vnorm (Matrix.vecMul y (S * A)) ≤ vnorm (Matrix.vecMul y (S * A * R ω)) ∧
        vnorm (Matrix.vecMul y (S * A * R ω)) ≤ (1 + ε) * vnorm (Matrix.vecMul y (S * A)))}
      ≤ ENNReal.ofReal (1 / 10))
    (hAMM : ∀ {p q : ℕ} (P : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix (Fin q) (Fin d) ℝ),
      μ {ω | ε / Real.sqrt m * frob P * frob Q <
        frob (P * R ω * (R ω).transpose * Q.transpose - P * Q.transpose)} ≤ ENNReal.ofReal (1 / 10)) :
    ENNReal.ofReal (4 / 5) ≤ μ {ω |
      (∀ X' : Matrix (Fin n) (Fin m) ℝ,
        (∀ X : Matrix (Fin n) (Fin m) ℝ,
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B)) ∧
      (∀ X' : Matrix (Fin n) (Fin m) ℝ, (X' * (S * A)).rank ≤ k →
        (∀ X : Matrix (Fin n) (Fin m) ℝ, (X * (S * A)).rank ≤ k →
          frob (X' * (S * A) * R ω - A * R ω) ≤ frob (X * (S * A) * R ω - A * R ω)) →
        ∀ B : Matrix (Fin n) (Fin d) ℝ, B.rank ≤ k →
          frob (X' * (S * A) - A) ≤ (1 + 40 * ε) * frob (A - B))} := by
  exact MathProofLib.Thm47.woodruff_theorem47 μ A S R ε hε hε1 hS hSE hAMM
