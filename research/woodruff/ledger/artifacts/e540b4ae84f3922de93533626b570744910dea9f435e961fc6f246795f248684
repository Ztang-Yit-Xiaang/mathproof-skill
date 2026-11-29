import Mathlib
import MathProofLib.Modular
import MathProofLib.LS
import MathProofLib.L49
import MathProofLib.BSS
import MathProofLib.L48

/-!
Woodruff, "Sketching as a Tool for Numerical Linear Algebra" (arXiv 1411.4357), §4.2.1, Lemma 55.
The proof is our own; the layers it uses are in the shared library (`MathProofLib`).

Survey text (setup, p. 70 and p. 80): compute Z₁ ∈ ℝ^{n×k} with orthonormal columns and
‖A − AZ₁Z₁ᵀ‖_F² ≤ (1 + 1/9)‖A − A_k‖_F²; sample with RandSampling(Z₁, s, p), s = Θ(k log k),
getting Ω₁, D₁ with (32); let M = Z₁ᵀΩ₁D₁ = UΣV_Mᵀ (SVD); compute
S₁ = BssSamplingSparse(V_M, (A − AZ₁Z₁ᵀ)ᵀΩ₁D₁, 4k, .5); set C₁ = AΩ₁D₁S₁ ∈ ℝ^{m×4k}.
"Lemma 55. With probability at least .8, ‖A − C₁C₁†A‖_F² ≤ 90·‖A − A_k‖_F²."

Encoding, with departures recorded.
* Z₁ is an input satisfying its guarantee (`hZgood`), stated against every rank-≤k B.
* Sampling (DEC with the user, 2026-11-11): s ≥ 400k²/9 pairwise-independent leverage-score
  samples, instead of s = Θ(k log k). This is what our second-moment Theorem 17 needs for (32)
  at ε = 1/2 with failure probability 0.09. ΩD is `sampleMat`, as in our Lemma 49 file.
* V_M: any factorization M = R·V_Mᵀ with V_MᵀV_M = I_k (the SVD gives one, R = UΣ). The claim
  holds for every such factorization, and one exists on the event.
* BssSamplingSparse is read through its guarantee, as in our Corollary 54: the weights s₁ on the
  s rows of V_M are nonnegative, at most 4k are non-zero, λ_k(Σ s₁ⱼ vⱼvⱼᵀ) ≥ (1 − √(k/4k))² = 1/4,
  and Σ s₁ⱼ‖W bⱼ‖² ≤ Σ ‖W bⱼ‖² for the columns bⱼ of (A − AZ₁Z₁ᵀ)Ω₁D₁. Weights meeting this exist
  on the event (our Theorem 50).
* W is the sparse embedding (CountSketch) of our Theorem 9 file. It is required to embed the
  column space of A − AZ₁Z₁ᵀ (ξ ≥ 800n²) instead of only the s sampled columns
  (ξ = O(s²/ε²)). The sampled columns are scaled columns of that matrix, so this removes any need
  to condition on the sampling. It changes the sketch size only.
* C₁ = AΩ₁D₁S₁ is A·ΩD·diag(√s₁) (m×s, at most 4k non-zero columns). It has the same column space
  as the survey's m×4k matrix, so the same projection C₁C₁†A.
* C₁C₁†A is C₁·P for any P minimizing ‖A − C₁X‖_F; the first conjunct also gives an explicit X
  with the bound (non-vacuity).
* The constant 90 is replaced by 2410/9 ≈ 268, which is what these hypotheses give:
  (1 + 8·3·10)·(10/9). 8 = 1/(½·¼) from (32) and the λ_k bound, 3 = (1 + ½)/(1 − ½) from the sketch,
  10 from Lemma 49. See COMPARISON.md for the survey's 80.
-/

open MeasureTheory ProbabilityTheory

/-- Frobenius norm. -/
noncomputable def frob {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ a, ∑ b, M a b ^ 2)

/-- The sketch of a vector: bucket `j` collects `σ i * v i` over the coordinates `i` hashed to `j`. -/
def sketch {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (v : Fin n → ℝ) : Fin r → ℝ :=
  fun j => ∑ i, if h i = j then σ i * v i else 0

/-- The product ΩD of RandSampling: column j is e_{I j} scaled by 1/√(q_{I j} s). -/
noncomputable def sampleMat {n s : ℕ} (I : Fin s → Fin n) (q : Fin n → ℝ) :
    Matrix (Fin n) (Fin s) ℝ :=
  fun i j => if I j = i then 1 / Real.sqrt (q i * s) else 0

namespace MathProofLib.L55

open MeasureTheory ProbabilityTheory Matrix


namespace L55

/-- If GGᵀ ≽ c·I with c > 0, then W = Gᵀ(GGᵀ)⁻¹ is a right inverse of G and ‖yᵀW‖² ≤ ‖y‖²/c. -/
theorem right_inv_bound {k s : ℕ} (G : Matrix (Fin k) (Fin s) ℝ) (c : ℝ) (hc : 0 < c)
    (hG : ∀ x : Fin k → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G * G.transpose) *ᵥ x)) :
    G * (G.transpose * (G * G.transpose)⁻¹) = 1 ∧
      ∀ y : Fin s → ℝ, (y ᵥ* (G.transpose * (G * G.transpose)⁻¹)) ⬝ᵥ
        (y ᵥ* (G.transpose * (G * G.transpose)⁻¹)) ≤ (y ⬝ᵥ y) / c := by
  set N := G * G.transpose with hN
  have hdet : IsUnit N.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := hG v
    rw [hNv, dotProduct_zero] at this
    have hvv : 0 < v ⬝ᵥ v := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      simp only [dotProduct]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩
    nlinarith
  have hNi : N * N⁻¹ = 1 := mul_nonsing_inv N hdet
  have hNsym : N.transpose = N := by rw [hN, transpose_mul, transpose_transpose]
  have hNisym : (N⁻¹).transpose = N⁻¹ := by rw [transpose_nonsing_inv, hNsym]
  refine ⟨by rw [← Matrix.mul_assoc, hNi], fun y => ?_⟩
  set u := y ᵥ* (G.transpose * N⁻¹) with hu
  -- u = N⁻¹ (G y)
  have hu' : u = N⁻¹ *ᵥ (G *ᵥ y) := by
    rw [hu, ← mulVec_transpose, transpose_mul, transpose_transpose, hNisym, mulVec_mulVec]
  -- Gᵀu = Π y with Π = Gᵀ N⁻¹ G
  set py := G.transpose *ᵥ u with hpy
  have h1 : c * (u ⬝ᵥ u) ≤ py ⬝ᵥ py := by
    have := hG u
    rw [hN, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at this
    exact this
  -- ‖py‖² = y ⬝ py, because Π is a symmetric projection
  have h2 : py ⬝ᵥ py = y ⬝ᵥ py := by
    have e1 : py ⬝ᵥ py = u ⬝ᵥ (N *ᵥ u) := by
      rw [hpy, hN, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      exact dotProduct_comm _ _
    have e2 : N *ᵥ u = G *ᵥ y := by rw [hu', mulVec_mulVec, hNi, one_mulVec]
    rw [e1, e2, hpy]
    conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    exact dotProduct_comm _ _
  -- Cauchy–Schwarz: (y ⬝ py)² ≤ (y ⬝ y)(py ⬝ py), so ‖py‖² ≤ ‖y‖²
  have h3 : py ⬝ᵥ py ≤ y ⬝ᵥ y := by
    have hcs : (y ⬝ᵥ py) ^ 2 ≤ (y ⬝ᵥ y) * (py ⬝ᵥ py) := by
      simp only [dotProduct]
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y py
      simpa [sq] using this
    have hp : 0 ≤ py ⬝ᵥ py := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [← h2] at hcs
    rcases hp.eq_or_lt with h | h
    · rw [← h]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · nlinarith
  rw [le_div_iff₀ hc]
  linarith


/-! ## Lemma 55: the deterministic core -/

/-- Rows: ‖YW‖_F² ≤ ‖Y‖_F²/c from the row bound. -/
theorem fs_mul_le {m s k : ℕ} (Y : Matrix (Fin m) (Fin s) ℝ) (W : Matrix (Fin s) (Fin k) ℝ) (c : ℝ)
    (hc : 0 < c) (hrow : ∀ y : Fin s → ℝ, (y ᵥ* W) ⬝ᵥ (y ᵥ* W) ≤ (y ⬝ᵥ y) / c) :
    frob (Y * W) ^ 2 ≤ frob Y ^ 2 / c := by
  have h1 : (0 : ℝ) ≤ ∑ a, ∑ b, (Y * W) a b ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ ∑ a, ∑ b, Y a b ^ 2 := by positivity
  unfold frob
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := hrow (Y a)
  simp only [dotProduct, ← sq] at h
  exact h

theorem quad_gram {k s : ℕ} (G : Matrix (Fin k) (Fin s) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ ((G * G.transpose) *ᵥ x) = (x ᵥ* G) ⬝ᵥ (x ᵥ* G) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem det55 {m n k s ξ : ℕ} (hk : 0 < k) (hks : 4 * k ≤ s) (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) (hZ : Z.transpose * Z = 1)
    (hZgood : ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
      frob (A - A * Z * Z.transpose) ^ 2 ≤ (1 + 1 / 9) * frob (A - B) ^ 2)
    (P : Matrix (Fin n) (Fin s) ℝ)
    (h17 : ∀ x : Fin k → ℝ, (1 - 1 / 2) * ∑ a, x a ^ 2 ≤
      ∑ j, (∑ a, x a * (Z.transpose * P) a j) ^ 2)
    (h49 : ∑ a, ∑ b, ((A - A * Z * Z.transpose) * P) a b ^ 2 ≤
      10 * ∑ a, ∑ b, (A - A * Z * Z.transpose) a b ^ 2)
    (b : Fin s → Fin ξ → ℝ)
    (hemb : ∀ j, (1 - 1 / 2) * ∑ a, ((A - A * Z * Z.transpose) * P) a j ^ 2 ≤ ∑ l, b j l ^ 2 ∧
      ∑ l, b j l ^ 2 ≤ (1 + 1 / 2) * ∑ a, ((A - A * Z * Z.transpose) * P) a j ^ 2) :
    (∃ R : Matrix (Fin k) (Fin k) ℝ, ∃ V : Matrix (Fin s) (Fin k) ℝ, V.transpose * V = 1 ∧
        Z.transpose * P = R * V.transpose) ∧
      ∀ (R : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin s) (Fin k) ℝ), V.transpose * V = 1 →
        Z.transpose * P = R * V.transpose →
        (∃ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) ∧ (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k ∧
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) ∧
          ∑ j, s₁ j * ∑ l, b j l ^ 2 ≤ ∑ j, ∑ l, b j l ^ 2) ∧
        ∀ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) → (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k →
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) →
          ∑ j, s₁ j * ∑ l, b j l ^ 2 ≤ ∑ j, ∑ l, b j l ^ 2 →
          (∃ X : Matrix (Fin s) (Fin n) ℝ, X.rank ≤ k ∧ ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
            frob (A - A * P * Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X) ^ 2 ≤
              2410 / 9 * frob (A - B) ^ 2) ∧
          ∀ P' : Matrix (Fin s) (Fin n) ℝ,
            (∀ X : Matrix (Fin s) (Fin n) ℝ,
              frob (A - A * P * Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P') ≤
              frob (A - A * P * Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X)) →
            ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
              frob (A - A * P * Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P') ^ 2 ≤
                2410 / 9 * frob (A - B) ^ 2 := by
  set E := A - A * Z * Z.transpose with hEdef
  set M := Z.transpose * P with hM
  have hsumsq : ∀ (w : Fin s → ℝ), ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp [dotProduct, sq]
  have hsumsqk : ∀ (w : Fin k → ℝ), ∑ j, w j ^ 2 = w ⬝ᵥ w := fun w => by simp [dotProduct, sq]
  -- (32): MMᵀ ≽ ½ I
  have hMM : ∀ x : Fin k → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((M * M.transpose) *ᵥ x) := by
    intro x
    have h := h17 x
    rw [quad_gram, ← hsumsqk]
    have e : ∑ j, (∑ a, x a * M a j) ^ 2 = (x ᵥ* M) ⬝ᵥ (x ᵥ* M) := by
      simp [dotProduct, vecMul, sq]
    rw [e] at h
    linarith
  refine ⟨?_, ?_⟩
  · -- a factorization M = R Vᵀ with orthonormal V exists
    obtain ⟨U, lam, hU1, hU2, hdec⟩ :=
      BSS.spectral (M * M.transpose) (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
    have hlam : ∀ j, 1 / 2 ≤ lam j := by
      intro j
      set e : Fin k → ℝ := Pi.single j 1 with he
      have hUe : U.transpose *ᵥ (U *ᵥ e) = e := by rw [mulVec_mulVec, hU1, one_mulVec]
      have hx : (U *ᵥ e) ⬝ᵥ (U *ᵥ e) = 1 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hUe, he]; simp
      have h := hMM (U *ᵥ e)
      rw [hx, hdec, BSS.conj_quad, hUe, he] at h
      simpa [Pi.single_apply] using h
    have hlam0 : ∀ j, 0 < lam j := fun j => lt_of_lt_of_le (by norm_num) (hlam j)
    set d : Fin k → ℝ := fun j => Real.sqrt (lam j) with hd
    have hd0 : ∀ j, d j ≠ 0 := fun j => (Real.sqrt_pos.mpr (hlam0 j)).ne'
    have hdd : ∀ j, d j * d j = lam j := fun j => Real.mul_self_sqrt (hlam0 j).le
    set Q := U * diagonal (fun j => (d j)⁻¹) * U.transpose with hQ
    have hQsym : Q.transpose = Q := by
      rw [hQ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        diagonal_transpose, Matrix.mul_assoc]
    refine ⟨U * diagonal d * U.transpose, M.transpose * Q, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQsym,
        show Q * M * (M.transpose * Q) = Q * (M * M.transpose) * Q by simp only [Matrix.mul_assoc],
        hdec, hQ, BSS.conj_mul U hU1, BSS.conj_mul U hU1]
      have : (fun j => (d j)⁻¹ * lam j * (d j)⁻¹) = fun _ => (1 : ℝ) := by
        funext j; rw [← hdd j]; field_simp [hd0 j]
      rw [this, diagonal_one, Matrix.mul_one, hU2]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQsym, ← Matrix.mul_assoc, hQ,
        BSS.conj_mul U hU1]
      have : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := by
        funext j; exact mul_inv_cancel₀ (hd0 j)
      rw [this, diagonal_one, Matrix.mul_one, hU2, Matrix.one_mul]
  intro R V hV hMRV
  have hVV : ∀ y : Fin k → ℝ, (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hV, one_mulVec]
  have hMT : ∀ x : Fin k → ℝ, x ᵥ* M = V *ᵥ (R.transpose *ᵥ x) := fun x => by
    rw [← mulVec_transpose, hMRV, Matrix.transpose_mul, Matrix.transpose_transpose, mulVec_mulVec]
  have hRx : ∀ x : Fin k → ℝ, 1 / 2 * (x ⬝ᵥ x) ≤ (R.transpose *ᵥ x) ⬝ᵥ (R.transpose *ᵥ x) := by
    intro x
    have := hMM x
    rw [quad_gram, hMT, hVV] at this
    exact this
  refine ⟨?_, ?_⟩
  · -- Algorithm 2's weights exist (our Theorem 50)
    have hv : ∀ a c : Fin k, ∑ j, V j a * V j c = if a = c then 1 else 0 := by
      intro a c
      have := congrFun (congrFun hV a) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hkr : k < 4 * k := by omega
    obtain ⟨s₁, hs0, hcard, hlow, htr⟩ := woodruff_theorem50 (fun j c => V j c) hv b (4 * k)
      (by omega) hkr hks
    have hq : (1 - Real.sqrt ((k : ℝ) / ((4 * k : ℕ) : ℝ))) ^ 2 = 1 / 4 := by
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [show ((k : ℝ) / ((4 * k : ℕ) : ℝ)) = (1 / 2) ^ 2 by push_cast; field_simp; norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    refine ⟨s₁, hs0, hcard, fun x => ?_, htr⟩
    have := hlow x
    rw [hq] at this
    exact this
  intro s₁ hs0 _ hlow htr
  set D := Matrix.diagonal (fun j => Real.sqrt (s₁ j)) with hD
  set S := P * D with hS
  set G := Z.transpose * S with hG
  have hGM : G = M * D := by rw [hG, hS, hM, Matrix.mul_assoc]
  have hGG : ∀ x : Fin k → ℝ, 1 / 8 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((G * G.transpose) *ᵥ x) := by
    intro x
    rw [quad_gram, hGM, ← vecMul_vecMul, hMT, hD]
    set y := R.transpose *ᵥ x
    have e : ((V *ᵥ y) ᵥ* Matrix.diagonal (fun j => Real.sqrt (s₁ j))) ⬝ᵥ
        ((V *ᵥ y) ᵥ* Matrix.diagonal (fun j => Real.sqrt (s₁ j))) =
        ∑ j, s₁ j * (∑ c, V j c * y c) ^ 2 := by
      simp only [dotProduct, vecMul_diagonal]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (s₁ j) * Real.sqrt (s₁ j) = s₁ j := Real.mul_self_sqrt (hs0 j)
      have hVy : (V *ᵥ y) j = ∑ c, V j c * y c := rfl
      rw [show (V *ᵥ y) j * Real.sqrt (s₁ j) * ((V *ᵥ y) j * Real.sqrt (s₁ j)) =
        (V *ᵥ y) j ^ 2 * (Real.sqrt (s₁ j) * Real.sqrt (s₁ j)) by ring, hsq, hVy]
      ring
    rw [e]
    have h1 := hlow y
    have h2 := hRx x
    rw [hsumsqk] at h1
    linarith
  obtain ⟨hGW, hrow⟩ := L55.right_inv_bound G (1 / 8) (by norm_num) hGG
  set W := G.transpose * (G * G.transpose)⁻¹ with hW
  have hEA : A = A * Z * Z.transpose + E := by rw [hEdef]; abel
  obtain ⟨⟨X, hXr, hX⟩, -⟩ := lemma48_core A Z hZ E hEA S W hGW
  -- ‖ESW‖² ≤ 8‖ES‖²
  have h1 : frob (E * S * W) ^ 2 ≤ 8 * frob (E * S) ^ 2 := by
    have := fs_mul_le (E * S) W (1 / 8) (by norm_num) hrow
    calc _ ≤ frob (E * S) ^ 2 / (1 / 8) := this
      _ = 8 * frob (E * S) ^ 2 := by ring
  -- ‖ES‖² ≤ 30‖E‖²
  have hEcol : ∀ j, ∑ a, (E * P) a j ^ 2 = ∑ a, ((A - A * Z * Z.transpose) * P) a j ^ 2 :=
    fun j => rfl
  have h2 : frob (E * S) ^ 2 ≤ 30 * frob E ^ 2 := by
    have eES : frob (E * S) ^ 2 = ∑ j, s₁ j * ∑ a, (E * P) a j ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ a, ∑ b, (E * S) a b ^ 2 := by positivity
      unfold frob
      rw [Real.sq_sqrt h0, hS, ← Matrix.mul_assoc, hD]
      simp only [mul_diagonal, mul_pow, Real.sq_sqrt (hs0 _)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have eE : frob E ^ 2 = ∑ a, ∑ b, E a b ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ a, ∑ b, E a b ^ 2 := by positivity
      unfold frob
      rw [Real.sq_sqrt h0]
    have eEP : ∑ a, ∑ b, (E * P) a b ^ 2 = ∑ j, ∑ a, (E * P) a j ^ 2 := Finset.sum_comm
    have c1 : ∑ j, s₁ j * ∑ a, (E * P) a j ^ 2 ≤ 2 * ∑ j, s₁ j * ∑ l, b j l ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        have := mul_le_mul_of_nonneg_left (hemb j).1 (hs0 j)
        nlinarith
    have c2 : ∑ j, ∑ l, b j l ^ 2 ≤ 3 / 2 * ∑ j, ∑ a, (E * P) a j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => le_of_le_of_eq (hemb j).2 (by norm_num)
    rw [eES, eE]
    have := h49
    rw [eEP] at this
    linarith
  have hfE : frob E ^ 2 ≥ 0 := sq_nonneg _
  have hAS : ∀ Y : Matrix (Fin s) (Fin n) ℝ, A * P * D * Y = A * S * Y := fun Y => by
    rw [hS, Matrix.mul_assoc A P D]
  have hmain : frob (A - A * S * X) ^ 2 ≤ 241 * frob E ^ 2 := by linarith
  refine ⟨⟨X, hXr, fun B hB => ?_⟩, fun P' hP' B hB => ?_⟩
  · rw [hAS]
    have := hZgood B hB
    nlinarith
  · have h3 : frob (A - A * P * D * P') ^ 2 ≤ frob (A - A * P * D * X) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP' X) 2
    rw [hAS, hAS] at h3
    have := hZgood B hB
    rw [hAS]
    nlinarith

/-- Union bound when two of the three events are measurable (Carathéodory for the third). -/
theorem prob_comb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G9 G17 G49 T : Set Ω) (hm17 : MeasurableSet G17) (hm49 : MeasurableSet G49)
    (h9 : ENNReal.ofReal (1 - 1 / 100) ≤ μ G9) (h17 : ENNReal.ofReal (1 - 9 / 100) ≤ μ G17)
    (h49 : ENNReal.ofReal 0.9 ≤ μ G49) (hsub : G9 ∩ (G17 ∩ G49) ⊆ T) :
    ENNReal.ofReal 0.8 ≤ μ T := by
  have hG : MeasurableSet (G17 ∩ G49) := hm17.inter hm49
  have hsplit := measure_inter_add_diff (μ := μ) G9 hG
  have hc17 : μ G17ᶜ ≤ ENNReal.ofReal (9 / 100) := by
    rw [prob_compl_eq_one_sub hm17]
    calc 1 - μ G17 ≤ 1 - ENNReal.ofReal (1 - 9 / 100) := tsub_le_tsub_left h17 1
      _ = ENNReal.ofReal (9 / 100) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have hc49 : μ G49ᶜ ≤ ENNReal.ofReal (1 / 10) := by
    rw [prob_compl_eq_one_sub hm49]
    calc 1 - μ G49 ≤ 1 - ENNReal.ofReal 0.9 := tsub_le_tsub_left h49 1
      _ = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have hdiff : μ (G9 \ (G17 ∩ G49)) ≤ ENNReal.ofReal (19 / 100) := by
    calc μ (G9 \ (G17 ∩ G49)) ≤ μ (G17ᶜ ∪ G49ᶜ) := measure_mono fun ω hω => by
          simp only [Set.mem_diff, Set.mem_inter_iff, not_and_or] at hω
          rcases hω.2 with h | h
          · exact Or.inl h
          · exact Or.inr h
      _ ≤ μ G17ᶜ + μ G49ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (9 / 100) + ENNReal.ofReal (1 / 10) := add_le_add hc17 hc49
      _ = ENNReal.ofReal (19 / 100) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h1 : ENNReal.ofReal 0.8 + ENNReal.ofReal (19 / 100) ≤
      μ (G9 ∩ (G17 ∩ G49)) + ENNReal.ofReal (19 / 100) := by
    calc ENNReal.ofReal 0.8 + ENNReal.ofReal (19 / 100) = ENNReal.ofReal (1 - 1 / 100) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ μ G9 := h9
      _ = μ (G9 ∩ (G17 ∩ G49)) + μ (G9 \ (G17 ∩ G49)) := hsplit.symm
      _ ≤ _ := add_le_add le_rfl hdiff
  exact ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1).trans (measure_mono hsub)

end L55

open L55 in
theorem woodruff_lemma55 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n k s ξ : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hZ : Z.transpose * Z = 1)
    (hZgood : ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
      frob (A - A * Z * Z.transpose) ^ 2 ≤ (1 + 1 / 9) * frob (A - B) ^ 2)
    (I : Ω → Fin s → Fin n) (hI : ∀ j, Measurable fun ω => I ω j)
    (hlaw : ∀ j i, μ {ω | I ω j = i} = ENNReal.ofReal ((∑ a, Z i a ^ 2) / k))
    (hind : ∀ j j', j ≠ j' → IndepFun (fun ω => I ω j) (fun ω => I ω j') μ)
    (hs : 400 * (k : ℝ) ^ 2 / 9 ≤ s)
    (h : Ω → Fin m → Fin ξ) (σ : Ω → Fin m → ℝ) (hξ : 800 * (n : ℝ) ^ 2 ≤ ξ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin ξ,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (ξ : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin m), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.8 ≤ μ {ω |
      (∃ R : Matrix (Fin k) (Fin k) ℝ, ∃ V : Matrix (Fin s) (Fin k) ℝ, V.transpose * V = 1 ∧
        Z.transpose * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) = R * V.transpose) ∧
      ∀ (R : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin s) (Fin k) ℝ), V.transpose * V = 1 →
        Z.transpose * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) = R * V.transpose →
        (∃ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) ∧ (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k ∧
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) ∧
          ∑ j, s₁ j * ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 ≤
          ∑ j, ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2) ∧
        ∀ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) → (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k →
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) →
          ∑ j, s₁ j * ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 ≤
          ∑ j, ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 →
          (∃ X : Matrix (Fin s) (Fin n) ℝ, X.rank ≤ k ∧ ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
            frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
              Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X) ^ 2 ≤ 2410 / 9 * frob (A - B) ^ 2) ∧
          ∀ P : Matrix (Fin s) (Fin n) ℝ,
            (∀ X : Matrix (Fin s) (Fin n) ℝ,
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P) ≤
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X)) →
            ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P) ^ 2 ≤ 2410 / 9 * frob (A - B) ^ 2} := by
  set p : Fin n → ℝ := fun i => (∑ a, Z i a ^ 2) / k with hp
  set E := A - A * Z * Z.transpose with hEdef
  have hIv : Measurable (fun ω => I ω) := measurable_pi_iff.mpr hI
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : 4 * k ≤ s := by
    have : (4 * k : ℝ) ≤ s := by nlinarith
    exact_mod_cast this
  have h9 := woodruff_theorem9 μ E (1 / 2) (1 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by
      have e : 2 * (n : ℝ) ^ 2 / ((1 / 100) * (1 / 2) ^ 2) = 800 * n ^ 2 := by ring
      rw [e]; exact hξ) h σ hmeas σmeas hpair σsign σfour hσind
  have h17 := woodruff_theorem17_second_moment μ Z hZ I hI hlaw hind (1 / 2) (9 / 100)
    (by norm_num) (by norm_num) (by
      have e : (k : ℝ) ^ 2 / ((1 / 2) ^ 2 * (9 / 100)) = 400 * k ^ 2 / 9 := by ring
      rw [e]; exact hs)
  have h49 := woodruff_lemma49 μ Z hZ I hI hlaw E
  set T17 : Set (Fin s → Fin n) := {J | ∀ x : Fin k → ℝ,
      (1 - 1 / 2) * ∑ a, x a ^ 2 ≤ ∑ j, (∑ a, x a * (Z.transpose * sampleMat J p) a j) ^ 2 ∧
      ∑ j, (∑ a, x a * (Z.transpose * sampleMat J p) a j) ^ 2 ≤ (1 + 1 / 2) * ∑ a, x a ^ 2}
    with hT17
  set T49 : Set (Fin s → Fin n) := {J | ∑ a, ∑ b, (E * sampleMat J p) a b ^ 2 ≤
      10 * ∑ a, ∑ b, E a b ^ 2} with hT49
  have h17' : ENNReal.ofReal (1 - 9 / 100) ≤ μ ((fun ω => I ω) ⁻¹' T17) := h17
  have h49' : ENNReal.ofReal 0.9 ≤ μ ((fun ω => I ω) ⁻¹' T49) := h49
  refine prob_comb μ _ _ _ _ (hIv (Set.toFinite T17).measurableSet)
    (hIv (Set.toFinite T49).measurableSet) h9 h17' h49' ?_
  intro ω hω
  obtain ⟨hω9, hω17, hω49⟩ := hω
  have hemb : ∀ j, (1 - 1 / 2) * ∑ a, (E * sampleMat (I ω) p) a j ^ 2 ≤
      ∑ l, sketch (h ω) (σ ω) (fun a => (E * sampleMat (I ω) p) a j) l ^ 2 ∧
      ∑ l, sketch (h ω) (σ ω) (fun a => (E * sampleMat (I ω) p) a j) l ^ 2 ≤
        (1 + 1 / 2) * ∑ a, (E * sampleMat (I ω) p) a j ^ 2 :=
    fun j => hω9 (fun i => sampleMat (I ω) p i j)
  exact det55 hk hks A Z hZ hZgood (sampleMat (I ω) p) (fun x => (hω17 x).1) hω49
    (fun j l => sketch (h ω) (σ ω) (fun a => (E * sampleMat (I ω) p) a j) l) hemb

end MathProofLib.L55

theorem woodruff_lemma55 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m n k s ξ : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (hZ : Z.transpose * Z = 1)
    (hZgood : ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
      frob (A - A * Z * Z.transpose) ^ 2 ≤ (1 + 1 / 9) * frob (A - B) ^ 2)
    (I : Ω → Fin s → Fin n) (hI : ∀ j, Measurable fun ω => I ω j)
    (hlaw : ∀ j i, μ {ω | I ω j = i} = ENNReal.ofReal ((∑ a, Z i a ^ 2) / k))
    (hind : ∀ j j', j ≠ j' → IndepFun (fun ω => I ω j) (fun ω => I ω j') μ)
    (hs : 400 * (k : ℝ) ^ 2 / 9 ≤ s)
    (h : Ω → Fin m → Fin ξ) (σ : Ω → Fin m → ℝ) (hξ : 800 * (n : ℝ) ^ 2 ≤ ξ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin ξ,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (ξ : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin m), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal 0.8 ≤ μ {ω |
      (∃ R : Matrix (Fin k) (Fin k) ℝ, ∃ V : Matrix (Fin s) (Fin k) ℝ, V.transpose * V = 1 ∧
        Z.transpose * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) = R * V.transpose) ∧
      ∀ (R : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin s) (Fin k) ℝ), V.transpose * V = 1 →
        Z.transpose * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) = R * V.transpose →
        (∃ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) ∧ (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k ∧
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) ∧
          ∑ j, s₁ j * ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 ≤
          ∑ j, ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2) ∧
        ∀ s₁ : Fin s → ℝ, (∀ j, 0 ≤ s₁ j) → (Finset.univ.filter fun j => s₁ j ≠ 0).card ≤ 4 * k →
          (∀ x : Fin k → ℝ, 1 / 4 * ∑ b, x b ^ 2 ≤ ∑ j, s₁ j * (∑ b, V j b * x b) ^ 2) →
          ∑ j, s₁ j * ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 ≤
          ∑ j, ∑ l, sketch (h ω) (σ ω) (fun a => ((A - A * Z * Z.transpose) *
            sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k)) a j) l ^ 2 →
          (∃ X : Matrix (Fin s) (Fin n) ℝ, X.rank ≤ k ∧ ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
            frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
              Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X) ^ 2 ≤ 2410 / 9 * frob (A - B) ^ 2) ∧
          ∀ P : Matrix (Fin s) (Fin n) ℝ,
            (∀ X : Matrix (Fin s) (Fin n) ℝ,
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P) ≤
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * X)) →
            ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
              frob (A - A * sampleMat (I ω) (fun i => (∑ a, Z i a ^ 2) / k) *
                Matrix.diagonal (fun j => Real.sqrt (s₁ j)) * P) ^ 2 ≤ 2410 / 9 * frob (A - B) ^ 2} := by
  exact MathProofLib.L55.woodruff_lemma55 μ hk A Z hZ hZgood I hI hlaw hind hs h σ hξ hmeas σmeas hpair σsign σfour hσind
