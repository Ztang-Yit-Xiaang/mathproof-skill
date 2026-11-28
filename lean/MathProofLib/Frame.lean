import MathProofLib.Defs

/-!
Frame lemmas on the squared Frobenius norm and inner product, with Pythagoras for orthonormal
columns, and an orthonormal frame for a column space (`L5'`). Shared by Theorems 9, 23 and 47 and
Lemmas 48 and 55.

Moved here from the kernel-checked Woodruff proof file `a3cbe0e1e77142a0…` (research/woodruff/ledger),
unchanged except for the namespace and the definitions shared through `MathProofLib.Defs`.
-/

open MeasureTheory

namespace MathProofLib

namespace Frame

/-- Squared Frobenius norm. -/
def fs {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : ℝ := ∑ a, ∑ b, M a b ^ 2

/-- Frobenius inner product. -/
def ip {m p : ℕ} (X Y : Matrix (Fin m) (Fin p) ℝ) : ℝ := ∑ a, ∑ b, X a b * Y a b

theorem fs_nonneg {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : 0 ≤ fs M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_eq {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : frob M = Real.sqrt (fs M) := rfl

theorem fs_transpose {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : fs M.transpose = fs M := by
  unfold fs
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frob_transpose {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : frob M.transpose = frob M := by
  rw [frob_eq, frob_eq, fs_transpose]

theorem fs_sub_comm {m p : ℕ} (X Y : Matrix (Fin m) (Fin p) ℝ) : fs (X - Y) = fs (Y - X) := by
  unfold fs
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.sub_apply]; ring

theorem frob_sub_comm {m p : ℕ} (X Y : Matrix (Fin m) (Fin p) ℝ) :
    frob (X - Y) = frob (Y - X) := by
  rw [frob_eq, frob_eq, fs_sub_comm]

/-- `fs` of a difference. -/
theorem fs_sub {m p : ℕ} (X Y : Matrix (Fin m) (Fin p) ℝ) :
    fs (X - Y) = fs X - 2 * ip X Y + fs Y := by
  unfold fs ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sub_apply]; ring

/-- From √a ≤ √b with a, b ≥ 0, get a ≤ b. -/
theorem le_of_sqrt_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Real.sqrt a ≤ Real.sqrt b) :
    a ≤ b :=
  calc a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
    _ ≤ Real.sqrt b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ = b := Real.sq_sqrt hb

theorem sum3_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

/-- ⟨X, YZ⟩ = ⟨YᵀX, Z⟩ (from our Lemma 45 file). -/
theorem ip_mul {m p q : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (Y : Matrix (Fin m) (Fin q) ℝ)
    (Z : Matrix (Fin q) (Fin p) ℝ) :
    ∑ a, ∑ b, X a b * (Y * Z) a b = ∑ c, ∑ b, (Y.transpose * X) c b * Z c b := by
  have hL : ∀ a b, X a b * (Y * Z) a b = ∑ c, X a b * Y a c * Z c b := fun a b => by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hR : ∀ c b, (Y.transpose * X) c b * Z c b = ∑ a, X a b * Y a c * Z c b := fun c b => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.transpose_apply]; ring
  simp only [hL, hR]
  exact sum3_swap _

/-- Pythagoras: `UᵀE = 0`, `UᵀU = 1` give ‖E − UT‖² = ‖E‖² + ‖T‖² (from our Lemma 45 file). -/
theorem pythag {n k d : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (E : Matrix (Fin n) (Fin d) ℝ) (hUE : U.transpose * E = 0) (T : Matrix (Fin k) (Fin d) ℝ) :
    fs (E - U * T) = fs E + fs T := by
  have h1 := ip_mul E U T
  have h2 := ip_mul (U * T) U T
  rw [hUE] at h1
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul] at h2
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at h1
  rw [fs_sub]
  unfold ip fs
  rw [h1]
  have h3 : ∑ i, ∑ j, (U * T) i j ^ 2 = ∑ a, ∑ j, T a j ^ 2 := by
    simp only [sq]; rw [h2]
  rw [h3]; ring

end Frame

/-- L5': an orthonormal basis of the column space, with both inclusions. -/
theorem L5' {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∃ k ≤ d, ∃ U : Matrix (Fin n) (Fin k) ℝ, U.transpose * U = 1 ∧
      (∀ x, ∃ z, A.mulVec x = U.mulVec z) ∧ (∀ z, ∃ x, A.mulVec x = U.mulVec z) := by
  let f := Matrix.toEuclideanLin A
  let W := LinearMap.range f
  let b := stdOrthonormalBasis ℝ W
  refine ⟨Module.finrank ℝ W, ?_,
    Matrix.of fun i a => WithLp.ofLp ((b a : W) : EuclideanSpace ℝ (Fin n)) i, ?_, ?_, ?_⟩
  · exact (LinearMap.finrank_range_le f).trans_eq finrank_euclideanSpace_fin
  · ext a c
    have h := orthonormal_iff_ite.mp b.orthonormal a c
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp only [Matrix.transpose_apply, Matrix.of_apply, dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x
    let w : W := ⟨f (WithLp.toLp 2 x), LinearMap.mem_range_self f _⟩
    refine ⟨fun a => b.repr w a, ?_⟩
    have hw := b.sum_repr w
    ext i
    have hi : ∑ a, b.repr w a * WithLp.ofLp ((b a : W) : EuclideanSpace ℝ (Fin n)) i
        = WithLp.ofLp ((w : W) : EuclideanSpace ℝ (Fin n)) i := by
      conv_rhs => rw [← hw]
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    have hA : WithLp.ofLp ((w : W) : EuclideanSpace ℝ (Fin n)) i = A.mulVec x i := rfl
    show A.mulVec x i = ∑ a, WithLp.ofLp ((b a : W) : EuclideanSpace ℝ (Fin n)) i * b.repr w a
    rw [← hA, ← hi]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · intro z
    let y : W := ∑ a, z a • b a
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp y.2
    refine ⟨WithLp.ofLp v, ?_⟩
    ext i
    have hy : WithLp.ofLp ((y : W) : EuclideanSpace ℝ (Fin n)) i
        = ∑ a, z a * WithLp.ofLp ((b a : W) : EuclideanSpace ℝ (Fin n)) i := by
      simp [y, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hA : A.mulVec (WithLp.ofLp v) i = WithLp.ofLp (f v) i := rfl
    show A.mulVec (WithLp.ofLp v) i = ∑ a, WithLp.ofLp ((b a : W) : EuclideanSpace ℝ (Fin n)) i * z a
    rw [hA, hv, hy]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end MathProofLib
