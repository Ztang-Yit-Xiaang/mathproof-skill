import MathProofLib.Defs
import MathProofLib.Frame

/-!
The CountSketch layer: Woodruff, Theorem 9, and the lemmas behind it (approximate matrix
multiplication, the JL moment, the sketch inner product).

Moved here from the kernel-checked Woodruff proof file `d9032e09f0b8a965…` (research/woodruff/ledger),
unchanged except for the namespace and the definitions shared through `MathProofLib.Defs`.
-/

open MeasureTheory ProbabilityTheory

namespace MathProofLib

/-- L1: a quadratic form is bounded by the Frobenius norm times the squared norm. -/
theorem L1 {k : ℕ} (M : Fin k → Fin k → ℝ) (z : Fin k → ℝ) :
    |∑ a, ∑ b, M a b * z a * z b| ≤ Real.sqrt (∑ a, ∑ b, M a b ^ 2) * ∑ a, z a ^ 2 := by
  have hB : ∑ a, ∑ b, (z a * z b) ^ 2 = (∑ a, z a ^ 2) ^ 2 := by
    rw [sq (∑ a, z a ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hS : ∑ a, ∑ b, M a b * z a * z b = ∑ a, ∑ b, M a b * (z a * z b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have key : (∑ a, ∑ b, M a b * z a * z b) ^ 2
      ≤ (∑ a, ∑ b, M a b ^ 2) * (∑ a, z a ^ 2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
      (fun p => M p.1 p.2) (fun p => z p.1 * z p.2)
    simp only [Fintype.sum_prod_type] at h
    rw [hS, ← hB]
    exact h
  have hz : 0 ≤ ∑ a, z a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc |∑ a, ∑ b, M a b * z a * z b|
      = Real.sqrt ((∑ a, ∑ b, M a b * z a * z b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ a, ∑ b, M a b ^ 2) * (∑ a, z a ^ 2) ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt (∑ a, ∑ b, M a b ^ 2) * ∑ a, z a ^ 2 := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hz]

/-- L2: with signs ±1, the sketch's squared norm is the vector's plus the colliding cross terms. -/
theorem L2 {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (v : Fin n → ℝ) :
    ∑ j, (sketch h σ v j) ^ 2 =
      ∑ i, v i ^ 2 + ∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * v i * v j else 0 := by
  have key : ∀ i i', (∑ j, (if h i = j then σ i * v i else 0) * (if h i' = j then σ i' * v i' else 0))
      = if h i = h i' then σ i * v i * (σ i' * v i') else 0 := by
    intro i i'
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    by_cases hh : h i = h i'
    · simp [hh]
    · simp [hh, Ne.symm hh]
  have split : ∀ i i', (if h i = h i' then σ i * v i * (σ i' * v i') else 0)
      = (if i = i' then v i ^ 2 else 0)
        + (if i ≠ i' ∧ h i = h i' then σ i * σ i' * v i * v i' else 0) := by
    intro i i'
    by_cases hii : i = i'
    · subst hii
      have hs : σ i * σ i = 1 := by
        rcases hσ i with h1 | h1 <;> rw [h1] <;> norm_num
      simp only [if_true, ne_eq, not_true_eq_false, false_and, if_false, add_zero]
      linear_combination (v i ^ 2) * hs
    · by_cases hh : h i = h i'
      · simp only [hh, hii, if_true, if_false, ne_eq, not_false_eq_true, and_self, zero_add]
        ring
      · simp [hii, hh]
  calc
    ∑ j, (sketch h σ v j) ^ 2
        = ∑ i, ∑ i', ∑ j, (if h i = j then σ i * v i else 0) * (if h i' = j then σ i' * v i' else 0) := by
      unfold sketch
      simp only [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ i', (if i = i' then v i ^ 2 else 0)
          + ∑ i, ∑ i', (if i ≠ i' ∧ h i = h i' then σ i * σ i' * v i * v i' else 0) := by
      simp only [key, split, Finset.sum_add_distrib]
    _ = _ := by
      simp [Finset.sum_ite_eq]

lemma L3_swap22 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma L3_expand_gen {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → ι → κ → κ → ℝ) :
    ∑ a, ∑ b, (∑ i, ∑ j, F i j a b) ^ 2
      = ∑ i, ∑ j, ∑ i', ∑ j', ∑ a, ∑ b, F i j a b * F i' j' a b := by
  calc ∑ a, ∑ b, (∑ i, ∑ j, F i j a b) ^ 2
        = ∑ a, ∑ b, ∑ i, ∑ j, ∑ i', ∑ j', F i j a b * F i' j' a b := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ i', ∑ j', F i j a b * F i' j' a b := L3_swap22 _
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => L3_swap22 _

lemma L3_expand {n k r : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (x : Fin n → Fin r) (s : Fin n → ℝ) :
    ∑ a, ∑ b, (∑ i, ∑ j, if i ≠ j ∧ x i = x j then s i * s j * U i a * U j b else 0) ^ 2
      = ∑ i, ∑ j, ∑ i', ∑ j',
          ((if i ≠ j ∧ x i = x j then (1:ℝ) else 0) * (if i' ≠ j' ∧ x i' = x j' then (1:ℝ) else 0))
            * (s i * s j * s i' * s j') * (∑ a, ∑ b, U i a * U j b * U i' a * U j' b) := by
  rw [L3_expand_gen (fun i j a b => if i ≠ j ∧ x i = x j then s i * s j * U i a * U j b else 0)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  beta_reduce
  split_ifs <;> ring

lemma L3_int_congr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, f ω = g ω) : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ :=
  congrArg (integral μ) (funext hfg)

lemma L3_integral_sum4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]
    (F : ι → ι → ι → ι → Ω → ℝ) (hF : ∀ i j k l, Integrable (F i j k l) μ) :
    ∫ ω, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l ω ∂μ = ∑ i, ∑ j, ∑ k, ∑ l, ∫ ω, F i j k l ω ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hF i j k l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hF i j k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hF i j k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hF i j k l]

lemma L3_pick {n : ℕ} (c : ℝ) (v : Fin n → Fin n → ℝ) (i j : Fin n) :
    ∑ i', ∑ j', (if i' = i ∧ j' = j then c else 0) * v i' j' = c * v i j := by
  rw [Fintype.sum_eq_single i (fun i' hi' => Finset.sum_eq_zero fun j' _ => by
      rw [if_neg (fun hh => hi' hh.1), zero_mul]),
    Fintype.sum_eq_single j (fun j' hj' => by rw [if_neg (fun hh => hj' hh.2), zero_mul]),
    if_pos ⟨rfl, rfl⟩]

lemma L3_sign_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (σ : Ω → Fin n → ℝ)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    {a b : Fin n} (hab : a ≠ b) : ∫ ω, σ ω a * σ ω b ∂μ = 0 := by
  have := σfour {a, b} (Finset.card_le_two.trans (by norm_num)) (by simp)
  simpa only [Finset.prod_pair hab] using this

lemma L3_sign_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (σ : Ω → Fin n → ℝ)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ∫ ω, σ ω a * σ ω b * σ ω c * σ ω d ∂μ = 0 := by
  have := σfour {a, b, c, d} Finset.card_le_four (by simp)
  have key : ∀ ω, ∏ t ∈ ({a, b, c, d} : Finset (Fin n)), σ ω t
      = σ ω a * σ ω b * σ ω c * σ ω d := by
    intro ω
    rw [Finset.prod_insert (by simp [hab, hac, had]), Finset.prod_insert (by simp [hbc, hbd]),
      Finset.prod_pair hcd]
    ring
  simpa only [key] using this

lemma L3_sign_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (σ : Ω → Fin n → ℝ)
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∫ ω, σ ω i * σ ω j * σ ω i' * σ ω j' ∂μ =
      if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then 1 else 0 := by
  have hsq : ∀ ω t, σ ω t * σ ω t = 1 := by
    intro ω t; rcases σsign ω t with e | e <;> rw [e] <;> norm_num
  split_ifs with hD
  · have h1 : ∀ ω, σ ω i * σ ω j * σ ω i' * σ ω j' = 1 := by
      intro ω
      rcases hD with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
        linear_combination (σ ω j * σ ω j) * hsq ω i + hsq ω j
    simp [h1]
  · by_cases h1 : i' = i
    · subst i'
      have hjj : j ≠ j' := fun e => hD (Or.inl ⟨rfl, e.symm⟩)
      refine (L3_int_congr μ fun ω => ?_).trans (L3_sign_two μ σ σfour hjj)
      linear_combination (σ ω j * σ ω j') * hsq ω i
    by_cases h2 : i' = j
    · subst i'
      have hij2 : i ≠ j' := fun e => hD (Or.inr ⟨rfl, e.symm⟩)
      refine (L3_int_congr μ fun ω => ?_).trans (L3_sign_two μ σ σfour hij2)
      linear_combination (σ ω i * σ ω j') * hsq ω j
    by_cases h3 : j' = i
    · subst j'
      have hji : j ≠ i' := fun e => h2 e.symm
      refine (L3_int_congr μ fun ω => ?_).trans (L3_sign_two μ σ σfour hji)
      linear_combination (σ ω j * σ ω i') * hsq ω i
    by_cases h4 : j' = j
    · subst j'
      have hii : i ≠ i' := fun e => h1 e.symm
      refine (L3_int_congr μ fun ω => ?_).trans (L3_sign_two μ σ σfour hii)
      linear_combination (σ ω i * σ ω i') * hsq ω j
    exact L3_sign_four μ σ σfour hij (fun e => h1 e.symm) (fun e => h3 e.symm)
      (fun e => h2 e.symm) (fun e => h4 e.symm) hij'

/-- L3: the second moment of the cross-term matrix, under pairwise-independent `h`,
4-wise-independent ±1 signs `σ`, and `h` independent of `σ`. -/
theorem L3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k r : ℕ} (hr : 0 < r) (U : Matrix (Fin n) (Fin k) ℝ)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ∫ ω, ∑ a, ∑ b, (∑ i, ∑ j, if i ≠ j ∧ h ω i = h ω j then σ ω i * σ ω j * U i a * U j b else 0) ^ 2 ∂μ
      ≤ ((∑ i, ∑ a, U i a ^ 2) ^ 2 + ∑ i, ∑ j, (∑ a, U i a * U j a) ^ 2) / r := by
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hab : ∀ ω i, |σ ω i| = 1 := by
    intro ω i; rcases σsign ω i with e | e <;> simp [e]
  have hfm : ∀ i j i' j' : Fin n, Measurable (fun x : Fin n → Fin r =>
      (if i ≠ j ∧ x i = x j then (1:ℝ) else 0) * (if i' ≠ j' ∧ x i' = x j' then (1:ℝ) else 0)) :=
    fun _ _ _ _ => measurable_of_finite _
  have hgm : ∀ i j i' j' : Fin n, Measurable (fun s : Fin n → ℝ => s i * s j * s i' * s j') := by
    intro i j i' j'; fun_prop
  -- integrability of each expanded term
  have hint : ∀ i j i' j' : Fin n, Integrable (fun ω =>
      ((if i ≠ j ∧ h ω i = h ω j then (1:ℝ) else 0) *
        (if i' ≠ j' ∧ h ω i' = h ω j' then (1:ℝ) else 0)) *
        (σ ω i * σ ω j * σ ω i' * σ ω j')) μ := by
    intro i j i' j'
    refine Integrable.of_bound
      (((hfm i j i' j').comp hmeas).mul ((hgm i j i' j').comp σmeas)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul, hab, mul_one]
    split_ifs <;> norm_num
  have hint' : ∀ i j i' j' : Fin n, Integrable (fun ω =>
      ((if i ≠ j ∧ h ω i = h ω j then (1:ℝ) else 0) *
        (if i' ≠ j' ∧ h ω i' = h ω j' then (1:ℝ) else 0)) *
        (σ ω i * σ ω j * σ ω i' * σ ω j') * (∑ a, ∑ b, U i a * U j b * U i' a * U j' b)) μ :=
    fun i j i' j' => (hint i j i' j').mul_const _
  -- collision probability
  have hcoll : ∀ i j : Fin n, i ≠ j →
      ∫ ω, (if h ω i = h ω j then (1:ℝ) else 0) ∂μ = 1 / r := by
    intro i j hij
    have hmeasA : ∀ a : Fin r, MeasurableSet {ω | h ω i = a ∧ h ω j = a} := fun a =>
      (Set.toFinite {x : Fin n → Fin r | x i = a ∧ x j = a}).measurableSet.preimage hmeas
    have hI : ∀ a : Fin r, Integrable
        (fun ω => Set.indicator {ω | h ω i = a ∧ h ω j = a} (1 : Ω → ℝ) ω) μ :=
      fun a => (integrable_const (1:ℝ)).indicator (hmeasA a)
    have hpt : ∀ ω, (if h ω i = h ω j then (1:ℝ) else 0)
        = ∑ a : Fin r, Set.indicator {ω | h ω i = a ∧ h ω j = a} (1 : Ω → ℝ) ω := by
      intro ω
      simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
      by_cases e : h ω i = h ω j
      · rw [if_pos e, Finset.sum_eq_single (h ω i)]
        · rw [if_pos ⟨rfl, e.symm⟩]
        · intro a _ ha; rw [if_neg]; rintro ⟨h1, -⟩; exact ha h1.symm
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · rw [if_neg e]; symm; refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg]; rintro ⟨h1, h2⟩; exact e (h1.trans h2.symm)
    have hval : ∀ a : Fin r,
        ∫ ω, Set.indicator {ω | h ω i = a ∧ h ω j = a} (1 : Ω → ℝ) ω ∂μ = 1 / (r:ℝ) ^ 2 := by
      intro a
      rw [integral_indicator_one (hmeasA a), measureReal_def, hpair i j hij a a,
        ENNReal.toReal_ofReal (by positivity)]
    rw [L3_int_congr μ hpt, integral_finsetSum _ (fun a _ => hI a)]
    simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    try ring
  -- one expectation term
  have hE : ∀ i j i' j' : Fin n, ∫ ω, ((if i ≠ j ∧ h ω i = h ω j then (1:ℝ) else 0) *
        (if i' ≠ j' ∧ h ω i' = h ω j' then (1:ℝ) else 0)) * (σ ω i * σ ω j * σ ω i' * σ ω j') ∂μ
      = if i ≠ j ∧ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) then 1 / (r:ℝ) else 0 := by
    intro i j i' j'
    by_cases hij : i = j
    · subst hij; simp
    by_cases hij' : i' = j'
    · subst hij'
      rw [if_neg]
      · simp
      · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
    have key : ∫ ω, ((if i ≠ j ∧ h ω i = h ω j then (1:ℝ) else 0) *
        (if i' ≠ j' ∧ h ω i' = h ω j' then (1:ℝ) else 0)) * (σ ω i * σ ω j * σ ω i' * σ ω j') ∂μ
        = (∫ ω, (if i ≠ j ∧ h ω i = h ω j then (1:ℝ) else 0) *
            (if i' ≠ j' ∧ h ω i' = h ω j' then (1:ℝ) else 0) ∂μ) *
          (∫ ω, σ ω i * σ ω j * σ ω i' * σ ω j' ∂μ) :=
      (hσind.comp (hfm i j i' j') (hgm i j i' j')).integral_fun_mul_eq_mul_integral
        ((hfm i j i' j').comp hmeas).aestronglyMeasurable
        ((hgm i j i' j').comp σmeas).aestronglyMeasurable
    rw [key, L3_sign_moment μ σ σsign σfour hij hij']
    by_cases hD : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)
    · rw [if_pos hD, if_pos ⟨hij, hD⟩, mul_one, ← hcoll i j hij]
      refine L3_int_congr μ fun ω => ?_
      rcases hD with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> by_cases e : h ω i = h ω j
      all_goals first
        | (simp [hij, Ne.symm hij, e]; done)
        | simp [hij, Ne.symm hij, e, Ne.symm e]
    · rw [if_neg hD, if_neg (fun hh => hD hh.2), mul_zero]
  -- per-(i,j) bound on the surviving terms
  have hinner : ∀ i j : Fin n, ∑ i', ∑ j',
      (if i ≠ j ∧ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) then 1 / (r:ℝ) else 0) *
        (∑ a, ∑ b, U i a * U j b * U i' a * U j' b)
      ≤ ((∑ a, U i a ^ 2) * (∑ b, U j b ^ 2) + (∑ a, U i a * U j a) ^ 2) / r := by
    intro i j
    have hA : ∑ a, ∑ b, U i a * U j b * U i a * U j b = (∑ a, U i a ^ 2) * (∑ b, U j b ^ 2) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hG : ∑ a, ∑ b, U i a * U j b * U j a * U i b = (∑ a, U i a * U j a) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hnn : 0 ≤ ((∑ a, U i a ^ 2) * (∑ b, U j b ^ 2) + (∑ a, U i a * U j a) ^ 2) / r := by
      positivity
    by_cases hij : i = j
    · rw [Finset.sum_eq_zero (fun i' _ => Finset.sum_eq_zero fun j' _ => by
        rw [if_neg (fun hh => hh.1 hij), zero_mul])]
      exact hnn
    · have hsplit : ∀ i' j' : Fin n,
          (if i ≠ j ∧ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) then 1 / (r:ℝ) else 0)
          = (if i' = i ∧ j' = j then 1 / (r:ℝ) else 0) + (if i' = j ∧ j' = i then 1 / (r:ℝ) else 0) := by
        intro i' j'
        by_cases h1 : i' = i ∧ j' = j
        · rw [if_pos ⟨hij, Or.inl h1⟩, if_pos h1, if_neg (fun h2 => hij (h1.1.symm.trans h2.1)),
            add_zero]
        · by_cases h2 : i' = j ∧ j' = i
          · rw [if_pos ⟨hij, Or.inr h2⟩, if_neg h1, if_pos h2, zero_add]
          · rw [if_neg (fun hh => hh.2.elim h1 h2), if_neg h1, if_neg h2, add_zero]
      simp_rw [hsplit, add_mul, Finset.sum_add_distrib]
      rw [L3_pick, L3_pick, hA, hG]
      exact le_of_eq (by ring)
  -- assemble
  rw [L3_int_congr μ (fun ω => L3_expand U (h ω) (σ ω)), L3_integral_sum4 _ hint']
  simp_rw [integral_mul_const, hE]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hinner i j).trans (le_of_eq ?_)
  rw [sq (∑ i, ∑ a, U i a ^ 2), Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]

/-- L4: for a matrix with orthonormal columns, both Frobenius quantities equal the column count. -/
theorem L4 {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1) :
    ∑ i, ∑ a, U i a ^ 2 = k ∧ ∑ i, ∑ j, (∑ a, U i a * U j a) ^ 2 = k := by
  have h : ∀ a b, ∑ i, U i a * U i b = (1 : Matrix (Fin k) (Fin k) ℝ) a b := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [Matrix.mul_apply] using this
  constructor
  · rw [Finset.sum_comm]
    simp_rw [sq, h, Matrix.one_apply_eq]
    simp
  · have e : ∀ i j, (∑ a, U i a * U j a) ^ 2
        = ∑ a, ∑ b, (U i a * U i b) * (U j a * U j b) := by
      intro i j
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e]
    calc ∑ i, ∑ j, ∑ a, ∑ b, (U i a * U i b) * (U j a * U j b)
        = ∑ i, ∑ a, ∑ b, ∑ j, (U i a * U i b) * (U j a * U j b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, ∑ i, ∑ j, (U i a * U i b) * (U j a * U j b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, (∑ i, U i a * U i b) * (∑ j, U j a * U j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul_sum]
      _ = k := by
          simp_rw [h, Matrix.one_apply]
          simp

/-- L5: the column space of any real matrix has an orthonormal basis of size at most `d`. -/
theorem L5 {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∃ k ≤ d, ∃ U : Matrix (Fin n) (Fin k) ℝ, U.transpose * U = 1 ∧ ∀ x, ∃ z, A.mulVec x = U.mulVec z := by
  obtain ⟨k, hk, U, hU, h, -⟩ := L5' A
  exact ⟨k, hk, U, hU, h⟩

/-- Helper: reorder a fourfold finite sum. -/
theorem H_sum4 {n k : ℕ} (g : Fin n → Fin n → Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, g i j a b = ∑ a, ∑ b, ∑ i, ∑ j, g i j a b := by
  calc ∑ i, ∑ j, ∑ a, ∑ b, g i j a b
      = ∑ p : Fin n × Fin n, ∑ q : Fin k × Fin k, g p.1 p.2 q.1 q.2 := by
        simp [Fintype.sum_prod_type]
    _ = ∑ q : Fin k × Fin k, ∑ p : Fin n × Fin n, g p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, g i j a b := by simp [Fintype.sum_prod_type]

/-- Helper: the cross term for `v = U z` is a quadratic form in `z`. -/
theorem H_cross {n r k : ℕ} (h : Fin n → Fin r) (s : Fin n → ℝ) (U : Matrix (Fin n) (Fin k) ℝ)
    (z : Fin k → ℝ) :
    ∑ i, ∑ j, (if i ≠ j ∧ h i = h j then s i * s j * U.mulVec z i * U.mulVec z j else 0) =
      ∑ a, ∑ b, (∑ i, ∑ j, if i ≠ j ∧ h i = h j then s i * s j * U i a * U j b else 0)
        * z a * z b := by
  have lhs : ∀ i j, (if i ≠ j ∧ h i = h j then s i * s j * U.mulVec z i * U.mulVec z j else 0) =
      ∑ a, ∑ b, (if i ≠ j ∧ h i = h j then s i * s j * U i a * U j b else 0) * z a * z b := by
    intro i j
    have hv : ∀ i, U.mulVec z i = ∑ a, U i a * z a := fun i => rfl
    split_ifs
    · rw [hv i, hv j, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => lhs i j]
  simp only [Finset.sum_mul]
  exact H_sum4 _

/-- Helper: orthonormal columns preserve the squared norm. -/
theorem H_norm {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1) (z : Fin k → ℝ) :
    ∑ i, (U.mulVec z i) ^ 2 = ∑ a, z a ^ 2 := by
  have e1 : ∑ i, (U.mulVec z i) ^ 2 = dotProduct (U.mulVec z) (U.mulVec z) := by
    simp [dotProduct, sq]
  rw [e1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- Helper: the deterministic bound when the Frobenius quantity is at most `ε²`. -/
theorem H_det {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1) (ε : ℝ) (hε : 0 < ε)
    (hF : ∑ a, ∑ b, (∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0) ^ 2
      ≤ ε ^ 2) (z : Fin k → ℝ) :
    (1 - ε) * ∑ i, (U.mulVec z i) ^ 2 ≤ ∑ j, (sketch h σ (U.mulVec z) j) ^ 2 ∧
      ∑ j, (sketch h σ (U.mulVec z) j) ^ 2 ≤ (1 + ε) * ∑ i, (U.mulVec z i) ^ 2 := by
  rw [L2 h σ hσ, H_cross h σ U z, H_norm U hU z]
  have h1 := L1 (fun a b => ∑ i, ∑ j,
    if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0) z
  beta_reduce at h1
  have h2 : Real.sqrt (∑ a, ∑ b,
      (∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0) ^ 2) ≤ ε := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt hF
  have h3 : 0 ≤ ∑ a, z a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  rw [abs_le] at h1
  constructor <;> nlinarith [h1.1, h1.2, h4]

/-- Helper: measurability of the cross-term entries. -/
theorem H_meas {Ω : Type*} [MeasurableSpace Ω] {n k r : ℕ} (U : Matrix (Fin n) (Fin k) ℝ)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ) :
    Measurable (fun ω => ∑ a, ∑ b, (∑ i, ∑ j,
      if i ≠ j ∧ h ω i = h ω j then σ ω i * σ ω j * U i a * U j b else 0) ^ 2) := by
  have hhi : ∀ i, Measurable fun ω => h ω i := fun i => (measurable_pi_apply i).comp hmeas
  have hσi : ∀ i, Measurable fun ω => σ ω i := fun i => (measurable_pi_apply i).comp σmeas
  have hset : ∀ i j, MeasurableSet {ω | i ≠ j ∧ h ω i = h ω j} := fun i j =>
    (MeasurableSet.const (i ≠ j)).inter (measurableSet_eq_fun (hhi i) (hhi j))
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  refine Measurable.pow_const ?_ 2
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (hset i j)
    ((((hσi i).mul (hσi j)).mul_const _).mul_const _) measurable_const

/-- Helper: a uniform bound on the cross-term quantity. -/
theorem H_bound {n k r : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∑ a, ∑ b, (∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0) ^ 2 ≤
      ∑ a, ∑ b, (∑ i, ∑ j, |U i a * U j b|) ^ 2 := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have e : |∑ i, ∑ j, (if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0)|
      ≤ ∑ i, ∑ j, |U i a * U j b| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · have hsi : |σ i| = 1 := by rcases hσ i with h' | h' <;> simp [h']
      have hsj : |σ j| = 1 := by rcases hσ j with h' | h' <;> simp [h']
      rw [show σ i * σ j * U i a * U j b = (σ i * σ j) * (U i a * U j b) by ring, abs_mul,
        abs_mul, hsi, hsj]
      simp
    · simp only [abs_zero]; exact abs_nonneg _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e 2

/-! ## The modular chain

Layer 1 (algebra). `sketch_inner`: ⟨Su, Sw⟩ = ⟨u, w⟩ + colliding cross terms.
Layer 2 (approximate matrix multiplication, any matrix `U`). `ammErr` is the entry of
`(SU)ᵀ(SU) − UᵀU`; `amm_second_moment`: E‖(SU)ᵀ(SU) − UᵀU‖_F² ≤ 2‖U‖_F⁴ / r.
  Corollary `jl_moment` (the survey's Theorem 14 shape): E[(‖Sv‖² − ‖v‖²)²] ≤ 2‖v‖⁴ / r.
Layer 3 (tail). `amm_tail`: P(‖(SU)ᵀ(SU) − UᵀU‖_F² ≥ η²) ≤ 2‖U‖_F⁴ / (r η²), via `markov_tail`.
Layer 4 (deterministic lifting). `embedding_of_small_amm`: orthonormal `U` and a small AMM error
give the embedding on the column space of `U`; `L5` lifts it to any `A`.
Layer 5. `woodruff_theorem9`: layer 3 at η = ε with ‖U‖_F² = k ≤ d (`L4`), then layer 4.
-/

/-- Layer 1: the sketch preserves inner products up to the colliding cross terms. -/
theorem sketch_inner {n r : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (u w : Fin n → ℝ) :
    ∑ j, sketch h σ u j * sketch h σ w j =
      ∑ i, u i * w i + ∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * u i * w j else 0 := by
  have key : ∀ i i', (∑ j, (if h i = j then σ i * u i else 0) * (if h i' = j then σ i' * w i' else 0))
      = if h i = h i' then σ i * u i * (σ i' * w i') else 0 := by
    intro i i'
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    by_cases hh : h i = h i'
    · simp [hh]
    · simp [hh, Ne.symm hh]
  have split : ∀ i i', (if h i = h i' then σ i * u i * (σ i' * w i') else 0)
      = (if i = i' then u i * w i else 0)
        + (if i ≠ i' ∧ h i = h i' then σ i * σ i' * u i * w i' else 0) := by
    intro i i'
    by_cases hii : i = i'
    · subst hii
      have hs : σ i * σ i = 1 := by
        rcases hσ i with h1 | h1 <;> rw [h1] <;> norm_num
      simp only [if_true, ne_eq, not_true_eq_false, false_and, if_false, add_zero]
      linear_combination (u i * w i) * hs
    · by_cases hh : h i = h i'
      · simp only [hh, hii, if_true, if_false, ne_eq, not_false_eq_true, and_self, zero_add]
        ring
      · simp [hii, hh]
  calc
    ∑ j, sketch h σ u j * sketch h σ w j
        = ∑ i, ∑ i', ∑ j, (if h i = j then σ i * u i else 0) * (if h i' = j then σ i' * w i' else 0) := by
      unfold sketch
      simp only [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ i', (if i = i' then u i * w i else 0)
          + ∑ i, ∑ i', (if i ≠ i' ∧ h i = h i' then σ i * σ i' * u i * w i' else 0) := by
      simp only [key, split, Finset.sum_add_distrib]
    _ = _ := by
      simp [Finset.sum_ite_eq]

/-- Entry `(a, b)` of the approximate-matrix-multiplication error `(SU)ᵀ(SU) − UᵀU`. -/
def ammErr {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ) (U : Matrix (Fin n) (Fin k) ℝ)
    (a b : Fin k) : ℝ :=
  ∑ j, sketch h σ (fun i => U i a) j * sketch h σ (fun i => U i b) j - ∑ i, U i a * U i b

/-- Layer 1: the AMM error is exactly the colliding cross term. -/
theorem ammErr_eq_cross {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (U : Matrix (Fin n) (Fin k) ℝ) (a b : Fin k) :
    ammErr h σ U a b = ∑ i, ∑ j, if i ≠ j ∧ h i = h j then σ i * σ j * U i a * U j b else 0 := by
  unfold ammErr
  rw [sketch_inner h σ hσ]
  ring

/-- Cauchy–Schwarz on rows: ‖UUᵀ‖_F² ≤ ‖U‖_F⁴. -/
theorem gram_le_frob_sq {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) :
    ∑ i, ∑ j, (∑ a, U i a * U j a) ^ 2 ≤ (∑ i, ∑ a, U i a ^ 2) ^ 2 := by
  rw [sq (∑ i, ∑ a, U i a ^ 2), Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Layer 2: second moment of the AMM error, for any matrix `U`. -/
theorem amm_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k r : ℕ} (hr : 0 < r) (U : Matrix (Fin n) (Fin k) ℝ)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ∫ ω, ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2 ∂μ ≤ 2 * (∑ i, ∑ a, U i a ^ 2) ^ 2 / r := by
  have e : (fun ω => ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2) = fun ω => ∑ a, ∑ b,
      (∑ i, ∑ j, if i ≠ j ∧ h ω i = h ω j then σ ω i * σ ω j * U i a * U j b else 0) ^ 2 := by
    funext ω; simp only [ammErr_eq_cross (h ω) (σ ω) (σsign ω)]
  rw [e]
  refine (L3 μ hr U h σ hmeas σmeas hpair σsign σfour hσind).trans ?_
  exact div_le_div_of_nonneg_right (by linarith [gram_le_frob_sq U]) (Nat.cast_nonneg r)

/-- Layer 2 corollary, the shape of the survey's Theorem 14: E[(‖Sv‖² − ‖v‖²)²] ≤ 2‖v‖⁴ / r. -/
theorem jl_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n r : ℕ} (hr : 0 < r) (v : Fin n → ℝ)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ∫ ω, (∑ j, sketch (h ω) (σ ω) v j ^ 2 - ∑ i, v i ^ 2) ^ 2 ∂μ ≤ 2 * (∑ i, v i ^ 2) ^ 2 / r := by
  have hm := amm_second_moment μ hr (fun i (_ : Fin 1) => v i) h σ hmeas σmeas hpair σsign σfour
    hσind
  simpa [ammErr, sq] using hm

/-- Markov's inequality for a nonnegative integrable function with a bounded mean. -/
theorem markov_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ) (hFnn : ∀ ω, 0 ≤ F ω) (hFint : Integrable F μ) {t c : ℝ} (ht : 0 < t)
    (hE : ∫ ω, F ω ∂μ ≤ c) :
    μ {ω | t ≤ F ω} ≤ ENNReal.ofReal (c / t) := by
  have hMk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hFnn) hFint t
  have hle : μ.real {ω | t ≤ F ω} ≤ c / t := by
    rw [le_div_iff₀ ht]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | t ≤ F ω})]
  exact ENNReal.ofReal_le_ofReal hle

/-- Layer 3: tail bound for the AMM error, for any matrix `U`. -/
theorem amm_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n k r : ℕ} (hr : 0 < r) (U : Matrix (Fin n) (Fin k) ℝ)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) {η : ℝ} (hη : 0 < η) :
    μ {ω | η ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2}
      ≤ ENNReal.ofReal (2 * (∑ i, ∑ a, U i a ^ 2) ^ 2 / r / η ^ 2) := by
  have hFc : (fun ω => ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2) = fun ω => ∑ a, ∑ b,
      (∑ i, ∑ j, if i ≠ j ∧ h ω i = h ω j then σ ω i * σ ω j * U i a * U j b else 0) ^ 2 := by
    funext ω; simp only [ammErr_eq_cross (h ω) (σ ω) (σsign ω)]
  have hFnn : ∀ ω, 0 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2 := fun ω =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hFmeas : Measurable (fun ω => ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2) := by
    rw [hFc]; exact H_meas U h σ hmeas σmeas
  have hFint : Integrable (fun ω => ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2) μ := by
    refine Integrable.mono' (integrable_const
      (∑ a, ∑ b, (∑ i, ∑ j, |U i a * U j b|) ^ 2)) hFmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn ω)]
    simp only [ammErr_eq_cross (h ω) (σ ω) (σsign ω)]
    exact H_bound U (h ω) (σ ω) (σsign ω)
  exact markov_tail μ _ hFnn hFint (pow_pos hη 2)
    (amm_second_moment μ hr U h σ hmeas σmeas hpair σsign σfour hσind)

/-- Layer 4: for orthonormal `U`, a small AMM error gives the embedding on the column space. -/
theorem embedding_of_small_amm {n r k : ℕ} (h : Fin n → Fin r) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (U : Matrix (Fin n) (Fin k) ℝ) (hU : U.transpose * U = 1)
    (ε : ℝ) (hε : 0 < ε) (hF : ∑ a, ∑ b, ammErr h σ U a b ^ 2 ≤ ε ^ 2) (z : Fin k → ℝ) :
    (1 - ε) * ∑ i, (U.mulVec z i) ^ 2 ≤ ∑ j, (sketch h σ (U.mulVec z) j) ^ 2 ∧
      ∑ j, (sketch h σ (U.mulVec z) j) ^ 2 ≤ (1 + ε) * ∑ i, (U.mulVec z i) ^ 2 := by
  simp only [ammErr_eq_cross h σ hσ] at hF
  exact H_det h σ hσ U hU ε hε hF z

/-- Layer 5: the survey's Theorem 9, with r ≥ 2d²/(δε²). -/
theorem woodruff_theorem9 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hr : 2 * (d : ℝ) ^ 2 / (δ * ε ^ 2) ≤ r)
    (h : Ω → Fin n → Fin r) (σ : Ω → Fin n → ℝ)
    (hmeas : Measurable h) (σmeas : Measurable σ)
    (hpair : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin r,
      μ {ω | h ω i = a ∧ h ω j = b} = ENNReal.ofReal (1 / (r : ℝ) ^ 2))
    (σsign : ∀ ω i, σ ω i = 1 ∨ σ ω i = -1)
    (σfour : ∀ T : Finset (Fin n), T.card ≤ 4 → T.Nonempty → ∫ ω, ∏ i ∈ T, σ ω i ∂μ = 0)
    (hσind : IndepFun h σ μ) :
    ENNReal.ofReal (1 - δ) ≤ μ {ω | ∀ x : Fin d → ℝ,
      (1 - ε) * ∑ i, (A.mulVec x i) ^ 2 ≤ ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ∧
      ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ≤ (1 + ε) * ∑ i, (A.mulVec x i) ^ 2} := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hA : ∀ x, A.mulVec x = 0 := fun x => by ext i; simp [Matrix.mulVec, dotProduct]
    have hset : {ω | ∀ x : Fin 0 → ℝ,
        (1 - ε) * ∑ i, (A.mulVec x i) ^ 2 ≤ ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ∧
        ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ≤ (1 + ε) * ∑ i, (A.mulVec x i) ^ 2}
        = Set.univ := by
      ext ω; simp [hA, sketch]
    rw [hset, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  obtain ⟨k, hk, U, hU, hAU⟩ := L5 A
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr0 : (0 : ℝ) < r :=
    lt_of_lt_of_le (div_pos (mul_pos two_pos (pow_pos hd' 2)) (mul_pos hδ (pow_pos hε 2))) hr
  have hrpos : 0 < r := by exact_mod_cast hr0
  -- Layer 3 at η = ε, with ‖U‖_F² = k ≤ d.
  have hS : μ {ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2} ≤ ENNReal.ofReal δ := by
    refine (amm_tail μ hrpos U h σ hmeas σmeas hpair σsign σfour hσind hε).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [(L4 U hU).1]
    have hkd : (k : ℝ) ≤ d := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkk : (k : ℝ) * k ≤ d * d := mul_le_mul hkd hkd hk0 hd'.le
    rw [div_le_iff₀ (pow_pos hε 2), div_le_iff₀ hr0]
    rw [div_le_iff₀ (mul_pos hδ (pow_pos hε 2))] at hr
    nlinarith
  -- Layer 4 on the complement, lifted to `A` by `L5`.
  have hsub : {ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2}ᶜ ⊆ {ω | ∀ x : Fin d → ℝ,
      (1 - ε) * ∑ i, (A.mulVec x i) ^ 2 ≤ ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ∧
      ∑ j, (sketch (h ω) (σ ω) (A.mulVec x) j) ^ 2 ≤ (1 + ε) * ∑ i, (A.mulVec x i) ^ 2} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
    rw [Set.mem_setOf_eq]
    intro x
    obtain ⟨z, hz⟩ := hAU x
    rw [hz]
    exact embedding_of_small_amm (h ω) (σ ω) (σsign ω) U hU ε hε hω.le z
  calc ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    _ ≤ 1 - μ {ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2} := tsub_le_tsub_left hS 1
    _ ≤ μ {ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2}ᶜ := by
        rw [tsub_le_iff_left]
        calc (1 : ENNReal) = μ ({ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2} ∪
              {ω | ε ^ 2 ≤ ∑ a, ∑ b, ammErr (h ω) (σ ω) U a b ^ 2}ᶜ) := by
              rw [Set.union_compl_self, measure_univ]
          _ ≤ _ := measure_union_le _ _
    _ ≤ _ := measure_mono hsub

end MathProofLib
