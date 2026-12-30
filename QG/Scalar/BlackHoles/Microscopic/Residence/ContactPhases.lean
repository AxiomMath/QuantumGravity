import QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection

/-! Restore the exact complex phases of disjoint outgoing columns in the
reciprocal contact. Each receiving row carries one phase. -/

noncomputable section

open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def realColumns (A : Matrix κ ι ℂ) : Matrix κ ι ℂ := fun k i => (‖A k i‖ : ℂ)

private def columnMass (A : Matrix κ ι ℂ) (i : ι) : ℝ := ∑ k, ‖A k i‖ ^ 2

private def contactResidual (A : Matrix κ ι ℂ) (i : ι) : ℝ := Real.sqrt (1 - columnMass A i)

private def rowPhase (A : Matrix κ ι ℂ) (k : κ) : ℂ :=
  if h : ∃ i, A k i ≠ 0 then A k h.choose / (‖A k h.choose‖ : ℂ) else 1

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem rowPhase_norm (A : Matrix κ ι ℂ) (k : κ) : ‖rowPhase A k‖ = 1 := by
  unfold rowPhase
  split
  next h => rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h.choose_spec)]
  next => exact norm_one

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem rowPhase_apply (A : Matrix κ ι ℂ)
    (hrow : ∀ k i j, A k i ≠ 0 → A k j ≠ 0 → i = j) (k : κ) (i : ι) :
    rowPhase A k * realColumns A k i = A k i := by
  by_cases h : A k i = 0
  · simp [realColumns, h]
  · have he : ∃ j, A k j ≠ 0 := ⟨i, h⟩
    have hc : he.choose = i := hrow k _ _ he.choose_spec h
    have hn : (‖A k i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp only [rowPhase, dite_eq_left he, hc, realColumns, div_mul_cancel₀ _ hn]

omit [DecidableEq ι] in
private theorem rowDiagonal_unitary (A : Matrix κ ι ℂ) :
    Matrix.diagonal (rowPhase A) ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
      RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, rowPhase_norm, one_pow,
      Complex.ofReal_one]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

omit [Fintype ι] [DecidableEq κ] in
private theorem realColumns_gram (A : Matrix κ ι ℂ)
    (hrow : ∀ k i j, A k i ≠ 0 → A k j ≠ 0 → i = j)
    (hmass : ∀ i, columnMass A i ≤ 1) :
    (realColumns A)ᵀ * realColumns A =
      Matrix.diagonal fun i => 1 - (contactResidual A i : ℂ) ^ 2 := by
  ext i j
  change (∑ k, (‖A k i‖ : ℂ) * (‖A k j‖ : ℂ)) = _
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, ← Complex.ofReal_pow,
      show contactResidual A i ^ 2 = 1 - columnMass A i from Real.sq_sqrt (sub_nonneg.mpr (hmass i)),
      Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel]
    simp only [columnMass, Complex.ofReal_sum, Complex.ofReal_mul, pow_two]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : A k i = 0
    · simp [hi]
    have hj : A k j = 0 := by
      by_contra hz
      exact h (hrow k i j hi hz)
    simp [hj]

/-- Complete the actual outgoing amplitudes with a single right unitary.
Unused receiving rows have unit phase, and unused source axes reflect. -/
def phasedContact (A : Matrix κ ι ℂ) (U : Matrix ι ι ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  mixedReciprocalContact (contactResidual A) (realColumns A) U (Matrix.diagonal (rowPhase A))

theorem phasedContact_unitary (A : Matrix κ ι ℂ) {U : Matrix ι ι ℂ}
    (hrow : ∀ k i j, A k i ≠ 0 → A k j ≠ 0 → i = j)
    (hmass : ∀ i, ∑ k, ‖A k i‖ ^ 2 ≤ 1) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    phasedContact A U ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ ∧ (phasedContact A U)ᵀ = phasedContact A U :=
  mixedReciprocalContact_symmetric_unitary (by intro k i; simp [realColumns])
    (realColumns_gram A hrow hmass) hU (rowDiagonal_unitary A)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private theorem realColumns_zero (A : Matrix κ ι ℂ) (i : ι) (hi : contactResidual A i = 1) (k : κ) :
    realColumns A k i = 0 := by
  have hm : 1 - columnMass A i ≥ 0 := by
    by_contra! h
    have hz := Real.sqrt_eq_zero_of_nonpos h.le
    change Real.sqrt (1 - columnMass A i) = 1 at hi
    rw [hz] at hi
    norm_num at hi
  have hh : contactResidual A i ^ 2 = 1 - columnMass A i := Real.sq_sqrt hm
  rw [hi, one_pow] at hh
  have hs : (∑ k, ‖A k i‖ ^ 2) = 0 := by
    change columnMass A i = 0
    linarith
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun l (_ : l ∈ (Finset.univ : Finset κ)) =>
    sq_nonneg ‖A l i‖)).mp hs k (Finset.mem_univ k)
  simp [realColumns, norm_eq_zero.mp (sq_eq_zero_iff.mp hk)]

theorem phasedContact_nonzero_read (A : Matrix κ ι ℂ) (U : Matrix ι ι ℂ)
    (hrow : ∀ k i j, A k i ≠ 0 → A k j ≠ 0 → i = j) (k : κ) (i : ι) :
    phasedContact A U (.inr k) (.inl i) = (A * U) k i := by
  rw [phasedContact, mixedReciprocalContact_nonzero_read (realColumns_zero A)]
  rw [Matrix.diagonal_transpose]
  have hM : Matrix.diagonal (rowPhase A) * realColumns A = A := by
    ext j l
    rw [Matrix.diagonal_mul, rowPhase_apply A hrow]
  rw [hM]

theorem phasedContact_zero_read (A : Matrix κ ι ℂ) (U : Matrix ι ι ℂ) :
    (phasedContact A U).toBlocks₁₁ =
      Uᵀ * Matrix.diagonal (fun i => (contactResidual A i : ℂ)) * U :=
  mixedReciprocalContact_zero_read (realColumns_zero A) U (Matrix.diagonal (rowPhase A))

theorem phasedContact_zero_effect (A : Matrix κ ι ℂ) {U : Matrix ι ι ℂ}
    (hmass : ∀ i, ∑ k, ‖A k i‖ ^ 2 ≤ 1) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (phasedContact A U).toBlocks₁₁ᴴ * (phasedContact A U).toBlocks₁₁ =
      Uᴴ * Matrix.diagonal (fun i => ((1 - ∑ k, ‖A k i‖ ^ 2 : ℝ) : ℂ)) * U := by
  rw [phasedContact, mixedReciprocalContact_zero_effect (realColumns_zero A) hU]
  have hh (i : ι) : contactResidual A i ^ 2 = 1 - ∑ k, ‖A k i‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (hmass i))
  simp only [hh]

end QG.Scalar.Microscopic
