import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitVacuumMixer
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A finite reciprocal fallback candidate with an isolated selected
column and a second lowering axis for the residual vacuum space. -/

noncomputable section

open Filter Matrix
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private monopoleGamma_mem from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact
open private contactResidual columnMass from QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases
open private blockDiagonal_unitary from QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection

private def fallbackVacuumIndex (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] private theorem fallbackVacuumIndex_symm_zero (n : ℕ) :
    (fallbackVacuumIndex n).symm 0 = .inl 0 := by
  apply (fallbackVacuumIndex n).injective
  simp only [Equiv.apply_symm_apply]
  rfl

@[simp] private theorem fallbackVacuumIndex_symm_succ {n : ℕ} (i : Fin n) :
    (fallbackVacuumIndex n).symm i.succ = .inr i := by
  apply (fallbackVacuumIndex n).injective
  simp only [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.add_comm i.val 1)

private def fallbackContactIndex (n : ℕ) :
    ((Fin 1 ⊕ Fin n) ⊕ (Unit ⊕ Unit)) ≃ (Fin (n + 1) ⊕ (Unit ⊕ Unit)) :=
  (fallbackVacuumIndex n).sumCongr (Equiv.refl _)

private def fallbackColumns {n : ℕ} (a : Fin n) (t u : ℂ) :
    Matrix (Unit ⊕ Unit) (Fin 1 ⊕ Fin n) ℂ
  | .inl _, .inl _ => t
  | .inr _, .inr i => if i = a then u else 0
  | _, _ => 0

private theorem fallbackColumns_rows {n : ℕ} (a : Fin n) (t u : ℂ)
    (k : Unit ⊕ Unit) (i j : Fin 1 ⊕ Fin n)
    (hi : fallbackColumns a t u k i ≠ 0) (hj : fallbackColumns a t u k j ≠ 0) :
    i = j := by
  rcases k with k | k <;> rcases i with i | i <;> rcases j with j | j <;>
    simp [fallbackColumns] at hi hj ⊢
  · exact Subsingleton.elim _ _
  · exact hi.1.trans hj.1.symm

private def fallbackMixer {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 U

private def fallbackCore {n : ℕ} (a : Fin n) (t u : ℂ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix ((Fin 1 ⊕ Fin n) ⊕ (Unit ⊕ Unit)) ((Fin 1 ⊕ Fin n) ⊕ (Unit ⊕ Unit)) ℂ :=
  phasedContact (fallbackColumns a t u) (fallbackMixer U)

/-- At the first vacuum row the selected mono exit has amplitude `t`.
The second exit has unmixed amplitude `u` at residual coordinate `a`.
Only the residual rows are mixed by `U`. -/
def partnerFallbackTwoExit {n : ℕ} (a : Fin n) (t u : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1) ⊕ (Unit ⊕ Unit)) (Fin (n + 1) ⊕ (Unit ⊕ Unit)) ℂ :=
  Matrix.reindex (fallbackContactIndex n) (fallbackContactIndex n) (fallbackCore a t u U)

private theorem fallbackColumns_mass {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) (i : Fin 1 ⊕ Fin n) :
    ∑ k, ‖fallbackColumns a t u k i‖ ^ 2 ≤ 1 := by
  rcases i with i | i
  · simpa [fallbackColumns, Fintype.sum_sum_type] using
      (pow_le_pow_left₀ (norm_nonneg t) ht 2)
  · by_cases h : i = a
    · simpa [fallbackColumns, Fintype.sum_sum_type, h] using
        (pow_le_pow_left₀ (norm_nonneg u) hu 2)
    · simp [fallbackColumns, Fintype.sum_sum_type, h]

private theorem reindex_unitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {M : Matrix ι ι ℂ}
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.reindex e e M ∈ Matrix.unitaryGroup κ ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hM
  apply Matrix.mem_unitaryGroup_iff'.mpr
  let E := Matrix.reindexRingEquiv ℂ e
  change star (E M) * E M = 1
  rw [show star (E M) = E (star M) from rfl, ← map_mul, h, map_one]

theorem partnerFallbackTwoExit_unitary {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    partnerFallbackTwoExit a t u U ∈ Matrix.unitaryGroup _ ℂ ∧
      (partnerFallbackTwoExit a t u U)ᵀ = partnerFallbackTwoExit a t u U := by
  have hW : fallbackMixer U ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin n) ℂ :=
    blockDiagonal_unitary (one_mem _) hU
  have h := phasedContact_unitary (fallbackColumns a t u) (fallbackColumns_rows a t u)
    (fallbackColumns_mass a ht hu) hW
  exact ⟨reindex_unitary _ h.1, congrArg (Matrix.reindex (fallbackContactIndex n)
    (fallbackContactIndex n)) h.2⟩

private def fallbackResidual {n : ℕ} (a : Fin n) (u : ℂ) (i : Fin n) : ℝ :=
  Real.sqrt (1 - ‖if i = a then u else 0‖ ^ 2)

private theorem fallbackResidual_read {n : ℕ} (a : Fin n) (t u : ℂ) :
    (fun i => (contactResidual (fallbackColumns a t u) i : ℂ)) =
      Sum.elim (fun _ => (Real.sqrt (1 - ‖t‖ ^ 2) : ℂ))
        (fun i => (fallbackResidual a u i : ℂ)) := by
  funext i
  cases i <;> simp [contactResidual, columnMass, fallbackColumns, Fintype.sum_sum_type, fallbackResidual]

private theorem fallbackCore_vacuum {n : ℕ} (a : Fin n) (t u : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    (fallbackCore a t u U).toBlocks₁₁ =
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => (Real.sqrt (1 - ‖t‖ ^ 2) : ℂ)))
        0 0 (contactZeroBlock (fallbackResidual a u) U) := by
  have hd : Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (Real.sqrt (1 - ‖t‖ ^ 2) : ℂ))
        (fun i => (fallbackResidual a u i : ℂ))) =
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 => (Real.sqrt (1 - ‖t‖ ^ 2) : ℂ)))
        0 0 (Matrix.diagonal (fun i => (fallbackResidual a u i : ℂ))) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]
  rw [fallbackCore, phasedContact_zero_read, fallbackResidual_read, hd, fallbackMixer,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [contactZeroBlock]

theorem partnerFallbackTwoExit_selected {n : ℕ} (a : Fin n) (t u : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (i : Fin (n + 1) ⊕ (Unit ⊕ Unit)) :
    partnerFallbackTwoExit a t u U i (.inl 0) =
      match i with
      | .inl j => if j = 0 then (Real.sqrt (1 - ‖t‖ ^ 2) : ℂ) else 0
      | .inr (.inl _) => t
      | .inr (.inr _) => 0 := by
  rcases i with i | (k | k)
  · change (fallbackCore a t u U).toBlocks₁₁ ((fallbackVacuumIndex n).symm i)
      ((fallbackVacuumIndex n).symm 0) = _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fallbackCore_vacuum]
    · simp [fallbackCore_vacuum]
  · cases k
    change fallbackCore a t u U (.inr (.inl ())) (.inl ((fallbackVacuumIndex n).symm 0)) = t
    rw [fallbackVacuumIndex_symm_zero, fallbackCore, phasedContact_nonzero_read _ _ (fallbackColumns_rows a t u)]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, fallbackColumns, fallbackMixer]
  · cases k
    change fallbackCore a t u U (.inr (.inr ())) (.inl ((fallbackVacuumIndex n).symm 0)) = 0
    rw [fallbackVacuumIndex_symm_zero, fallbackCore, phasedContact_nonzero_read _ _ (fallbackColumns_rows a t u)]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, fallbackColumns, fallbackMixer]

/-- At a residual input only the new outgoing row can emit. -/
theorem partnerFallbackTwoExit_residual_read {n : ℕ} (a : Fin n) (t u : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    partnerFallbackTwoExit a t u U (.inr (.inl ())) (.inl i.succ) = 0 ∧
    partnerFallbackTwoExit a t u U (.inr (.inr ())) (.inl i.succ) = u * U a i := by
  constructor
  · change fallbackCore a t u U (.inr (.inl ())) (.inl ((fallbackVacuumIndex n).symm i.succ)) = 0
    rw [fallbackVacuumIndex_symm_succ, fallbackCore,
      phasedContact_nonzero_read _ _ (fallbackColumns_rows a t u)]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, fallbackColumns, fallbackMixer]
  · change fallbackCore a t u U (.inr (.inr ())) (.inl ((fallbackVacuumIndex n).symm i.succ)) = _
    rw [fallbackVacuumIndex_symm_succ, fallbackCore,
      phasedContact_nonzero_read _ _ (fallbackColumns_rows a t u)]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, fallbackColumns, fallbackMixer]

/-- The two outgoing axes belong to separate reciprocal blocks. -/
theorem partnerFallbackTwoExit_exit_cross {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1) (hu₁ : ‖u‖ ≤ 1)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    partnerFallbackTwoExit a t u U (.inr (.inl ())) (.inr (.inr ())) = 0 := by
  let M := partnerFallbackTwoExit a t u U
  let old : Fin (n + 1) ⊕ (Unit ⊕ Unit) := .inr (.inl ())
  let new : Fin (n + 1) ⊕ (Unit ⊕ Unit) := .inr (.inr ())
  have hM := partnerFallbackTwoExit_unitary a ht₁ hu₁ hU
  have hnew : M new (.inl 0) = 0 := partnerFallbackTwoExit_selected a t u U new
  have hzero : M (.inl 0) new = 0 := by
    rw [show M (.inl 0) new = M new (.inl 0) from congrFun (congrFun hM.2.symm _) _, hnew]
  have hvac : (∑ j : Fin (n + 1), star (M (.inl j) (.inl 0)) * M (.inl j) new) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · rw [hj, hzero, mul_zero]
    · have h := partnerFallbackTwoExit_selected a t u U (.inl j)
      change M (.inl j) (.inl 0) = (if j = 0 then _ else 0) at h
      rw [h, ite_eq_right hj, star_zero, zero_mul]
  have horth := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM.1)
    (Sum.inl 0)) new
  have hne : (Sum.inl 0 : Fin (n + 1) ⊕ (Unit ⊕ Unit)) ≠ new := by simp [new]
  have hold : M old (.inl 0) = t := partnerFallbackTwoExit_selected a t u U old
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, Matrix.one_apply_ne hne] at horth
  change (∑ j : Fin (n + 1), star (M (.inl j) (.inl 0)) * M (.inl j) new) +
    (star (M old (.inl 0)) * M old new + star (M new (.inl 0)) * M new new) = 0 at horth
  rw [hvac, hold, hnew, star_zero, zero_mul, add_zero, zero_add] at horth
  exact (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr ht)

private theorem spectrum_fromBlocks_subset {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    spectrum ℂ (Matrix.fromBlocks A 0 0 B) ⊆ spectrum ℂ A ∪ spectrum ℂ B := by
  intro z hz
  by_contra h
  rw [Set.mem_union] at h
  push Not at h
  have hA := not_not.mp (mt spectrum.mem_iff.mpr h.1)
  have hB := not_not.mp (mt spectrum.mem_iff.mpr h.2)
  apply spectrum.mem_iff.mp hz
  have hsub : algebraMap ℂ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) z - Matrix.fromBlocks A 0 0 B =
      Matrix.fromBlocks (algebraMap ℂ (Matrix ι ι ℂ) z - A) 0 0
        (algebraMap ℂ (Matrix κ κ ℂ) z - B) := by
    ext (i | i) (j | j) <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hsub]
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA, hB⟩

private theorem fallback_sqrt_lt_one {t : ℂ} (ht : t ≠ 0) :
    Real.sqrt (1 - ‖t‖ ^ 2) < 1 := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr ht)]

/-- At any fixed finite positive level the combined vacuum matrix has
exponentially decaying powers in the Euclidean operator norm. -/
theorem partnerFallbackTwoExit_power_decay {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : t ≠ 0) (hu : u ≠ 0) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hobs : observesEigenvectors (U * Uᵀ) a) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k : ℕ in atTop,
      ‖(partnerFallbackTwoExit a t u U).toBlocks₁₁ ^ k‖ ≤ r ^ k := by
  have hread : (partnerFallbackTwoExit a t u U).toBlocks₁₁ =
      Matrix.reindexAlgEquiv ℂ ℂ (fallbackVacuumIndex n) (fallbackCore a t u U).toBlocks₁₁ := rfl
  apply visitMatrix_power_decay
  intro z hz
  rw [hread, AlgEquiv.spectrum_eq, fallbackCore_vacuum] at hz
  rcases spectrum_fromBlocks_subset _ _ hz with hz | hz
  · rw [spectrum_diagonal] at hz
    obtain ⟨_, rfl⟩ := hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact fallback_sqrt_lt_one ht
  · apply contactZeroBlock_spectrum_lt _ _ hU (fun _ => Real.sqrt_nonneg _)
      (fun i => (Real.sqrt_le_iff.mpr ⟨zero_le_one, by
        nlinarith [sq_nonneg ‖if i = a then u else 0‖]⟩)) (a := a) _ hobs z hz
    simpa [fallbackResidual] using fallback_sqrt_lt_one hu

theorem partnerFallbackTwoExit_tendsto {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : t ≠ 0) (hu : u ≠ 0) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hobs : observesEigenvectors (U * Uᵀ) a) :
    Tendsto (fun k : ℕ => ‖(partnerFallbackTwoExit a t u U).toBlocks₁₁ ^ k‖) atTop (𝓝 0) := by
  obtain ⟨r, hr, hbound⟩ := partnerFallbackTwoExit_power_decay a ht hu hU hobs
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)

theorem partnerFallbackTwoExit_second_active {n : ℕ} (a : Fin n) (t : ℂ) {u : ℂ}
    (hu : u ≠ 0) {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ i : Fin n, partnerFallbackTwoExit a t u U (.inr (.inr ())) (.inl i.succ) ≠ 0 := by
  have hrow : ∃ i, U a i ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) a) a
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, hz] at h
  obtain ⟨i, hi⟩ := hrow
  exact ⟨i, (partnerFallbackTwoExit_residual_read a t u U i).2 ▸ mul_ne_zero hu hi⟩

/-- The observing mixer supplies an actual finite reciprocal matrix
for each pair of nonzero slopes in the closed complex unit ball. -/
theorem exists_partnerFallbackTwoExit {n : ℕ} (a : Fin n) {t u : ℂ}
    (ht : t ≠ 0) (hu : u ≠ 0) (ht₁ : ‖t‖ ≤ 1) (hu₁ : ‖u‖ ≤ 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      let M := partnerFallbackTwoExit a t u U
      (M ∈ Matrix.unitaryGroup _ ℂ ∧ Mᵀ = M) ∧
        (∃ i : Fin n, M (.inr (.inr ())) (.inl i.succ) ≠ 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ k : ℕ in atTop, ‖M.toBlocks₁₁ ^ k‖ ≤ r ^ k := by
  obtain ⟨U, hU, hobs⟩ := exists_observingMixer a
  exact ⟨U, partnerFallbackTwoExit_unitary a ht₁ hu₁ hU,
    partnerFallbackTwoExit_second_active a t hu hU,
    partnerFallbackTwoExit_power_decay a ht hu hU hobs⟩

section Monopole

open QG.ScalarModel.BH

/-- The canonical monopole slope is nonzero and at most one in norm
at every positive barrier argument. -/
theorem partnerFallbackMonopoleSlope_norm (F : Barrier) {z : ℝ} (hz : 0 < z) :
    ‖(Real.sqrt (Γ F .scalar 0 z) : ℂ)‖ ∈ Set.Ioc (0 : ℝ) 1 := by
  have hp : 0 < Γ F .scalar 0 z := (div_pos (by positivity) (by positivity)).trans_le
    (QG.Scalar.Barriers.gamma_monopole_static F hz)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨Real.sqrt_pos.mpr hp,
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using (monopoleGamma_mem F hz).2⟩⟩

/-- With the canonical monopole slope the selected return is exactly
the original unmixed diagonal coefficient at that same barrier argument. -/
theorem partnerFallbackTwoExit_monopole_selected {n : ℕ} (a : Fin n) (F : Barrier)
    {z : ℝ} (hz : 0 < z) (u : ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin (n + 1) ⊕ (Unit ⊕ Unit)) :
    partnerFallbackTwoExit a (Real.sqrt (Γ F .scalar 0 z) : ℂ) u U i (.inl 0) =
      match i with
      | .inl j => if j = 0 then (Real.sqrt (1 - Γ F .scalar 0 z) : ℂ) else 0
      | .inr (.inl _) => (Real.sqrt (Γ F .scalar 0 z) : ℂ)
      | .inr (.inr _) => 0 := by
  rw [partnerFallbackTwoExit_selected]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (monopoleGamma_mem F hz).1]

end Monopole

end QG.Scalar.Microscopic
