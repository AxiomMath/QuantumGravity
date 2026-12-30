import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveInstall

/-! Scalar-sign covariance of the physical moving-reserve projection. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.MovingReserveSign

open MovingRowSet
open MovingDigitSupply (digits_pos)

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {first : ℕ} (S : Supply p first C τ)

/-- The physical scalar sign preserves each cell range of the installed reserve. -/
theorem range_sign (a : Cell) :
    MapsTo (unitaryOp x.θ.boundary.symmetry.sign) (range (attachment x S a))
      (range (attachment x S a)) := by
  unfold attachment
  by_cases h : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, h.2⟩
    let F := S.family a.scaleIndex h.1
    let margin := S.margin a h.1
    have h10 := S.start.trans h.1
    let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x F a' (digits_pos _) margin h10
    exact MovingAttachmentSign.attach_range_sign x F a' (digits_pos _) margin h10 ordered
  · rw [dite_eq_right h]
    rintro _ ⟨u, rfl⟩
    exact ⟨u, (map_zero (unitaryOp x.θ.boundary.symmetry.sign)).symm⟩

/-- The scalar sign commutes with the projection onto the closed sum of
the actual cell ranges. -/
theorem sign_commutes :
    Commute (MovingReserveSum.projection (attachment x S)) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := unitaryOp x.θ.boundary.symmetry.sign
  have h (a : Cell) (u : (MovingCellCoefficients.hilbert a c first
      (MovingDigitSupply.digits a.scaleIndex)).E) :
      ∃ z v, T (attachment x S a u) = attachment x S z v := by
    obtain ⟨v, hv⟩ := range_sign x S a (mem_range_self u)
    exact ⟨a, v, hv.symm⟩
  have hT : T.adjoint = T := (RowSign.sign_selfAdjoint x.θ.boundary.symmetry).star_eq
  apply MovingReserveSum.commutes (attachment x S) T h
  rw [hT]
  exact h

/-- Scalar-sign covariance on the moving projection used by the fixed compression. -/
theorem fixed_sign {j : ℕ} (S : Supply p (GlobalTableSpectrum.floor j) C τ) (F : Charts x S)
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j) :
    Commute (MovingReserveInstall.fixedInputs x S F E).moving (unitaryOp x.θ.boundary.symmetry.sign) :=
  sign_commutes x S

end QG.Scalar.Binding.MovingReserveSign
