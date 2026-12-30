import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingProduct
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingCut
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBoost
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSign
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalSource
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

/-! Symmetries of the physical reserve on the original boundary. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.PrivateMovingSymmetry

open PrivateSchedule (Schedule digits)
open PrivateMovingRows (attachment restrict)
open PrivateMovingProduct (projection fixedInputs mate_projection)
open PrivateMovingAttachment (admissible)
open MovingFillingFamilies (ActiveCell)
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option maxHeartbeats 1200000

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b}
    {τ : ℝ} (S : Schedule x p τ)

theorem cut (a : Cell) {U : Set Space3} (hU : MeasurableSet U)
    (u : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex)) :
    attachment S a (MovingAttachmentMomentum.input hU u) =
      RowMomentum.cut x U (attachment S a u) := by
  unfold attachment
  by_cases h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
    exact PrivateMovingCut.attach_cut S h.1 a' hU u (admissible S h.1 a' _) (admissible S h.1 a' _)
  · rw [dite_eq_right h]
    exact (map_zero (RowMomentum.cut x U)).symm

theorem sign (a : Cell)
    (u : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex)) :
    attachment S a (MovingAttachmentSign.input u) =
      x.θ.boundary.symmetry.sign (attachment S a u) := by
  unfold attachment
  by_cases h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
    exact PrivateMovingSign.attach_sign S h.1 a' u (admissible S h.1 a' _) (admissible S h.1 a' _)
  · rw [dite_eq_right h]
    exact (map_zero x.θ.boundary.symmetry.sign).symm

theorem rotate (a : Cell) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (u v : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex))
    (hv : MovingCellSections.curry x v =
      MovingAttachmentRotation.sectionRotate x a A hA (digits S a.scaleIndex)
        (MovingCellSections.curry x u)) :
    attachment S a v = x.F.boost A (attachment S a u) := by
  unfold attachment
  by_cases h : S.first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : ActiveCell a.scaleIndex := ⟨a,rfl,h.2⟩
    exact PrivateMovingBoost.attach_rotate S h.1 a' A hA u v hv (admissible S h.1 a' _)
      (admissible S h.1 a' _)
  · rw [dite_eq_right h]
    exact (map_zero (x.F.boost A)).symm

theorem cut_commutes {U : Set Space3} (hU : MeasurableSet U) :
    Commute (projection S) (RowMomentum.cut x U) := by
  have hT : (RowMomentum.cut x U).adjoint = RowMomentum.cut x U :=
    (RowMomentum.cut_projection x hU).isSelfAdjoint.star_eq
  apply MovingReserveSum.commutes (attachment S) _ (fun a u => ⟨a,_,(cut S a hU u).symm⟩)
  rw [hT]
  exact fun a u => ⟨a,_,(cut S a hU u).symm⟩

theorem momentum : QG.Canonical.BindingRanges.MomentumMap (projection S) := by
  intro U hU
  let k := c.length / c.hbar
  have hk : k ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)) c.quantum)
  let V := (fun q : Space3 => k⁻¹ • q) ⁻¹' U
  have hv : MeasurableSet V := (measurable_const_smul (k⁻¹)) hU
  have he : (fun z : Four => k • z.2) ⁻¹' V = Prod.snd ⁻¹' U := by
    ext z
    change k⁻¹ • (k • z.2) ∈ U ↔ z.2 ∈ U
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
  simpa only [RowMomentum.cut, show c.length / c.hbar = k from rfl, he] using cut_commutes S hv

theorem sign_commutes :
    Commute (projection S) (unitaryOp x.θ.boundary.symmetry.sign) := by
  let T := unitaryOp x.θ.boundary.symmetry.sign
  have hT : T.adjoint = T := (RowSign.sign_selfAdjoint x.θ.boundary.symmetry).star_eq
  apply MovingReserveSum.commutes (attachment S) T (fun a u => ⟨a,_,(sign S a u).symm⟩)
  rw [hT]
  exact fun a u => ⟨a,_,(sign S a u).symm⟩

theorem boost_commutes (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (projection S) (unitaryOp (x.F.boost A)) := by
  apply MovingReserveSum.commutes (attachment S) (unitaryOp (x.F.boost A))
  · intro a u
    obtain ⟨v,hv⟩ := MovingAttachmentRotation.exists_curry_rotate x A hA u
    exact ⟨a,v,(rotate S a A hA u v hv).symm⟩
  · intro a u
    obtain ⟨v,hv⟩ := MovingAttachmentRotation.exists_curry_rotate x (QG.Boson.inverseBoost A)
      (vacancyInverse_rest A hA) u
    refine ⟨a,v,?_⟩
    have hAdj : (unitaryOp (x.F.boost A)).adjoint = unitaryOp (x.F.boost A).symm :=
      (x.F.boost A).adjoint_eq_symm
    rw [hAdj]
    change (x.F.boost A).symm (attachment S a u) = attachment S a v
    rw [inverse_boost]
    exact (rotate S a _ _ u v hv).symm

theorem symmetries {j : ℕ} (hs : S.first ≤ GlobalTableSpectrum.floor j)
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j) :
    BindingPhysicalSource.MovingSymmetries (fixedInputs S hs E) where
  momentum := momentum (restrict S hs)
  sign := sign_commutes (restrict S hs)
  mate := mate_projection (restrict S hs)
  rotation := boost_commutes (restrict S hs)

end QG.Scalar.Binding.PrivateMovingSymmetry
