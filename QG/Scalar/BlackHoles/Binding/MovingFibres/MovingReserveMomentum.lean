import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveInstall

/-! The actual closed moving reserve reduces all physical momentum cuts. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (MomentumMap)
open scoped Classical

namespace QG.Scalar.Binding.MovingReserveMomentum

open MovingRowSet
open MovingDigitSupply (digits_pos)
open private activeAttachment from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingRowSet

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {first : ℕ} (S : Supply p first C τ)

/-- One physical momentum cut sends each attached cell range into itself,
including the zero ranges below the common floor. -/
theorem range_cut (a : Cell) {U : Set Space3} (hU : MeasurableSet U) :
    MapsTo (RowMomentum.cut x U) (Set.range (attachment x S a)) (Set.range (attachment x S a)) := by
  unfold attachment
  by_cases h : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
    let F := S.family a.scaleIndex h.1
    let margin := S.margin a h.1
    let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x F a' (digits_pos _) margin
      (S.start.trans h.1)
    exact MovingAttachmentMomentum.attach_range_cut x F a' (digits_pos _) margin ordered hU
  · rw [dite_eq_right h]
    rintro _ ⟨u, rfl⟩
    exact ⟨u, (map_zero (RowMomentum.cut x U)).symm⟩

/-- The physical momentum cuts reduce the full orthogonal sum of the
cell ranges. -/
theorem cut_commutes {U : Set Space3} (hU : MeasurableSet U) :
    Commute (MovingReserveSum.projection (attachment x S)) (RowMomentum.cut x U) := by
  let T := RowMomentum.cut x U
  have h (a : Cell) (u : (MovingCellCoefficients.hilbert a c first
      (MovingDigitSupply.digits a.scaleIndex)).E) :
      ∃ z w, T (attachment x S a u) = attachment x S z w := by
    obtain ⟨v, hv⟩ := range_cut x S a hU (Set.mem_range_self u)
    exact ⟨a, v, hv.symm⟩
  have hT : T.adjoint = T := (RowMomentum.cut_projection x hU).isSelfAdjoint.star_eq
  apply MovingReserveSum.commutes (attachment x S) T h
  rw [hT]
  exact h

/-- The same commutation in the original joint-charge coordinates of
the frozen binding interface. -/
theorem momentum :
    MomentumMap (MovingReserveSum.projection (attachment x S)) := by
  intro U hU
  let k := c.length / c.hbar
  have hk : k ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)) c.quantum)
  let V := (fun q : Space3 => k⁻¹ • q) ⁻¹' U
  have hv : MeasurableSet V := (measurable_const_smul (k⁻¹)) hU
  have he : (fun z : Four => k • z.2) ⁻¹' V = Prod.snd ⁻¹' U := by
    ext z
    change k⁻¹ • (k • z.2) ∈ U ↔ z.2 ∈ U
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  simpa only [RowMomentum.cut, show c.length / c.hbar = k from rfl, he] using cut_commutes x S hv

end QG.Scalar.Binding.MovingReserveMomentum
