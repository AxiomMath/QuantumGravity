import QG.Scalar.Scattering.DatedPackets.DatedScalarRow
import QG.Scalar.Scattering.DatedPackets.DatedSpectatorCut
import QG.Scalar.Scattering.Clustering.FastScalarOpening

/-! The scalar row in the branch coordinates of the conversion limit. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Canonical
open private spinTensorCount spinTensorCount_perm from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private fastScalarBranchFiltered from QG.Scalar.Scattering.Clustering.FastScalarBranch

private def datedScalarTensorFirst (π : Equiv.Perm (Fin 3)) (s : Spins 3) : Prop :=
  s (π 0) ≠ sc ∧ s (π 1) = sc ∧ s (π 2) = sc

private theorem datedScalarTensorFirst_count {π : Equiv.Perm (Fin 3)} {s : Spins 3}
    (h : datedScalarTensorFirst π s) : spinTensorCount s = 1 := by
  rw [← spinTensorCount_perm π s, spinTensorCount, Fin.sum_univ_three]
  exact by simp only [Function.comp_apply, ite_eq_right h.1, ite_eq_left h.2.1,
    ite_eq_left h.2.2, Nat.add_zero]

/-- Each nonzero scalar row entry has one tensor spin and two scalar spins. -/
theorem datedScalarRow_spin (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : Fin 2 → MarkKind) (G : Sector 2) (k : Shell 3) (s : Spins 3)
    (h : datedScalarRow c cut D L τ j G k s ≠ 0) : spinTensorCount s = 1 := by
  by_contra hCount
  apply h
  unfold datedScalarRow
  apply sum_eq_zero
  intro σ _
  apply sum_eq_zero
  intro π _
  have hMask : ¬ datedScalarTensorFirst π s := fun hm => hCount (datedScalarTensorFirst_count hm)
  unfold datedScalarTensorFirst at hMask
  simp only [datedScalarFactor, Function.comp_apply, ite_eq_right hMask, mul_zero, zero_mul]

private theorem datedScalarTensorFirst_band (r R : ℝ) {π : Equiv.Perm (Fin 3)}
    {s : Spins 3} (h : datedScalarTensorFirst π s) (k : Shell 3) :
    (∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R) ↔ ‖k (π 0)‖ ∈ Set.Icc r R := by
  refine ⟨fun hb => hb _ h.1, ?_⟩
  intro hb j hj
  obtain ⟨i, rfl⟩ := π.surjective j
  fin_cases i
  · exact hb
  · exact (hj h.2.1).elim
  · exact (hj h.2.2).elim

private def datedScalarBranchWeight (π : Equiv.Perm (Fin 3)) (s : Spins 3) : ℂ :=
  if datedScalarTensorFirst π s then 2 * datedBoseFactor 2 2 / (Real.sqrt 2 : ℂ) else 0

private theorem datedScalarBranch_entry (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (r R L τ : ℝ) (j : MarkKind) (u : Sector 2)
    (σ : Equiv.Perm (Fin 2)) (π : Equiv.Perm (Fin 3)) (k : Shell 3) (s : Spins 3) :
    (if ∀ l, s l ≠ sc → ‖k l‖ ∈ Set.Icc r R then
      2 * datedBoseFactor 2 2 * datedScalarFactor c cut D L τ j (k ∘ π) (s ∘ π) *
        datedOrder σ (cartesian c u) ![k (π 0) + k (π 1), k (π 2)] (fun _ => sc) else 0) =
    cis (τ * rareSplitGap (k (π 0), k (π 1))) *
      fastScalarBranch c cut D r R
        (datedScalarBranchWeight π s * Complex.I * datedFlightMark j sc) (datedScalarBranchWeight π s)
        (datedTensorAxes (s (π 0))).1 (datedTensorAxes (s (π 0))).2 L
        (fastCubicTrial c σ.symm u) (k ∘ π) := by
  simp only [datedScalarBranchWeight, datedScalarFactor, fastScalarBranch, fastScalarBranchFiltered,
    Function.comp_apply, datedOrder, fastCubicTrial]
  by_cases hSpin : datedScalarTensorFirst π s
  · have hOrderedSpin : s (π 0) ≠ sc ∧ s (π 1) = sc ∧ s (π 2) = sc := hSpin
    simp only [datedScalarTensorFirst_band r R hSpin k, ite_eq_left hSpin, ite_eq_left hOrderedSpin]
    split_ifs
    · simp only [div_eq_mul_inv]
      ring
    · simp only [mul_zero]
  · have hOrderedSpin : ¬ (s (π 0) ≠ sc ∧ s (π 1) = sc ∧ s (π 2) = sc) := hSpin
    simp only [ite_eq_right hSpin, ite_eq_right hOrderedSpin, mul_zero, zero_mul, zero_add, ite_self]

/-- Restricting the tensor momentum of a scalar row gives the scalar opening,
with one branch for each input and output permutation. -/
theorem FastScalarOpening.of_row {c : Constants} {x : Realized c} {cut : ShearCut} {D : RareGapCut}
    (r R : ℝ) {j : Fin 2 → MarkKind} {u : ℕ → Sector 2} {U : ℕ → x.H.E} {a t : ℕ → ℝ}
    (h : ∀ l, x.F.wave 3 (U l) =ᵐ[volume]
      datedScalarRow c cut D (a l)⁻¹ (a l * t l) j (cartesian c (u l))) :
    FastScalarOpening x cut D r R a t u (fun l => datedSpectatorCut x r R (U l)) := by
  refine ⟨Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3), inferInstance, Prod.snd, fun d => d.1.symm,
    fun d s => datedScalarBranchWeight d.2 s * Complex.I * datedFlightMark (j (d.1 0)) sc,
    fun d s => datedScalarBranchWeight d.2 s,
    fun d s => (datedTensorAxes (s (d.2 0))).1, fun d s => (datedTensorAxes (s (d.2 0))).2,
    ?_, ?_⟩
  · intro d s hd
    by_contra hCount
    have hMask : ¬ datedScalarTensorFirst d.2 s := fun hm =>
      hCount (datedScalarTensorFirst_count hm)
    simp only [datedScalarBranchWeight, ite_eq_right hMask, zero_mul, ne_eq, not_true_eq_false,
      or_self] at hd
  · intro l
    filter_upwards [datedSpectatorCut_wave x r R (U l), h l] with k hCut hRow s
    rw [hCut s, hRow, datedScalarRow, Fintype.sum_prod_type]
    by_cases hBand : ∀ j, s j ≠ sc → ‖k j‖ ∈ Set.Icc r R
    · simp only [ite_eq_left hBand]
      refine sum_congr rfl fun σ _ => sum_congr rfl fun π _ => ?_
      simpa only [ite_eq_left hBand] using
        datedScalarBranch_entry c cut D r R (a l)⁻¹ (a l * t l) (j (σ 0)) (u l) σ π k s
    · rw [ite_eq_right hBand]
      symm
      apply sum_eq_zero
      intro σ _
      apply sum_eq_zero
      intro π _
      simpa only [ite_eq_right hBand] using
        (datedScalarBranch_entry c cut D r R (a l)⁻¹ (a l * t l) (j (σ 0)) (u l) σ π k s).symm

end QG.Scalar.Scattering
