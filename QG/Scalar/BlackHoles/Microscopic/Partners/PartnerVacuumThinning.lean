import QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection

/-! Apply the common partner trigger at a whole stationary source level. -/

noncomputable section

open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The remaining coherent vacuum amplitude after a common partner trigger. -/
def partnerResidual (c τ : ℝ) : ℝ := Real.sqrt (1 - τ + τ * c^2)

theorem partnerResidual_sq (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    partnerResidual c τ ^ 2 = 1 - τ + τ * c^2 :=
  Real.sq_sqrt (add_nonneg (sub_nonneg.mpr hτ.2) (mul_nonneg hτ.1 (sq_nonneg _)))

theorem partnerResidual_bounds {c τ : ℝ} (hc : c ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1) :
    c ≤ partnerResidual c τ ∧ partnerResidual c τ - c ≤ Real.sqrt (1 - τ) := by
  have hd : 0 ≤ partnerResidual c τ := Real.sqrt_nonneg _
  have he := partnerResidual_sq c hτ
  have hc2 : c^2 ≤ 1 := by nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
  have hdiff : c^2 ≤ partnerResidual c τ ^ 2 := by
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hc2)]
  have hc' := (sq_le_sq₀ hc.1 hd).mp hdiff
  have hs : (partnerResidual c τ - c)^2 ≤ (Real.sqrt (1 - τ))^2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hτ.2)]
    have hab : 0 ≤ c * (partnerResidual c τ - c) := mul_nonneg hc.1 (sub_nonneg.mpr hc')
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (sq_nonneg c)]
  exact ⟨hc', (sq_le_sq₀ (sub_nonneg.mpr hc') (Real.sqrt_nonneg _)).mp hs⟩

theorem partnerTrigger_amplitude {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    0 ≤ 1 - Real.sqrt τ ∧ 1 - Real.sqrt τ ≤ Real.sqrt (1 - τ) := by
  have hn := Real.sqrt_nonneg τ
  have hs := Real.sq_sqrt hτ.1
  have hle : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ.2
  refine ⟨sub_nonneg.mpr hle, (sq_le_sq₀ (sub_nonneg.mpr hle) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr hτ.2)]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hle)]

/-- A symmetric unitary contact with the same right mixer and output
frame and a single physical transmission on all nonempty axes. -/
def partnerThinnedContact (c : ι → ℝ) (A : Matrix κ ι ℂ)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (τ : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  mixedReciprocalContact (fun i => partnerResidual (c i) τ)
    ((Real.sqrt τ : ℂ) • A) U V

omit [Fintype ι] [DecidableEq κ] in
private theorem partnerThinnedContact_gram {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ)^2)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (((Real.sqrt τ : ℂ) • A)ᵀ) * ((Real.sqrt τ : ℂ) • A) =
      Matrix.diagonal fun i => 1 - (partnerResidual (c i) τ : ℂ)^2 := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul]
  have hs : (Real.sqrt τ : ℂ) * (Real.sqrt τ : ℂ) = τ := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hτ.1]
  rw [hs]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      ← Complex.ofReal_pow, partnerResidual_sq _ hτ]
    push_cast
    ring
  · simp [Matrix.diagonal_apply_ne _ h]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem partnerThinnedContact_zero {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1)
    (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (i : ι) (hi : partnerResidual (c i) τ = 1) (k : κ) :
    ((Real.sqrt τ : ℂ) • A) k i = 0 := by
  by_cases ht : τ = 0
  · simp [ht]
  have he := partnerResidual_sq (c i) hτ
  rw [hi, one_pow] at he
  have hz : τ * (c i ^ 2 - 1) = 0 := by linarith
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht)
  have h : c i = 1 := (sq_eq_sq₀ (hc i).1 (zero_le_one : (0 : ℝ) ≤ 1)).mp
    (he'.trans (one_pow 2).symm)
  simp [hzero i h k]

theorem partnerThinnedContact_unitary {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hreal : ∀ i j, conj (A i j) = A i j)
    (hA : Aᵀ * A = Matrix.diagonal fun i => 1 - (c i : ℂ)^2)
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    partnerThinnedContact c A U V τ ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ ∧
      (partnerThinnedContact c A U V τ)ᵀ = partnerThinnedContact c A U V τ := by
  apply mixedReciprocalContact_symmetric_unitary _ (partnerThinnedContact_gram hA hτ) hU hV
  intro i j
  simp [hreal]

theorem partnerThinnedContact_vacuum {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (partnerThinnedContact c A U V τ).toBlocks₁₁ =
      Uᵀ * Matrix.diagonal (fun i => (partnerResidual (c i) τ : ℂ)) * U :=
  mixedReciprocalContact_zero_read (partnerThinnedContact_zero hc hzero hτ) U V

theorem partnerThinnedContact_nonempty {c : ι → ℝ} {A : Matrix κ ι ℂ}
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (i : κ) (j : ι) :
    partnerThinnedContact c A U V τ (.inr i) (.inl j) =
      (Real.sqrt τ : ℂ) * mixedReciprocalContact c A U V (.inr i) (.inl j) := by
  rw [partnerThinnedContact, mixedReciprocalContact_nonzero_read (partnerThinnedContact_zero hc hzero hτ),
    mixedReciprocalContact_nonzero_read hzero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]

end QG.Scalar.Microscopic
