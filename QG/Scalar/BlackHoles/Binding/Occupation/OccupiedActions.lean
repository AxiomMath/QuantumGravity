import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadixRotation
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSynthesis
import QG.Canonical.BlackHoles.EmissionCovariance
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation

/-! Covariance of the actual dyadic synthesis from covariance of its coefficient analysis. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped BigOperators

namespace QG.Scalar.Binding.OccupiedActions

open OccupiedSynthesis (E)
open OccupiedSynthesis.Reserve (good good_hasSum)
open MovingDigitSupply (digits digits_pos)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ}

def momentumPreimage (c : Constants) (U : Set Space3) : Set Space3 :=
  (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U

theorem momentumPreimage_measurable {U : Set Space3} (hU : MeasurableSet U) :
    MeasurableSet (momentumPreimage c U) :=
  ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU

/-- The cell analysis intertwines the four actions on the actual coefficient
spaces. The rest rotation is written on the canonical Bochner sections. -/
structure AnalysisCovariance (A : ∀ a : Cell, Between x.H (E c n a)) : Prop where
  momentum : ∀ (U : Set Space3) (hU : MeasurableSet U) (a : Cell) (v : x.H.E),
    A a (x.F.charge.P (Prod.snd ⁻¹' U) v) =
      MovingAttachmentMomentum.input (momentumPreimage_measurable (c := c) hU) (A a v)
  scalar : ∀ (a : Cell) (v : x.H.E),
    A a (x.θ.boundary.symmetry.sign v) = MovingAttachmentSign.input (A a v)
  mate : ∀ (a : Cell) (v : x.H.E),
    A a.mate (x.θ.boundary.symmetry.mate v) = MovingCellMate.input (A a v)
  rotation : ∀ (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (a : Cell) (v : x.H.E),
    MovingCellSections.curry x (A a (x.F.boost L v)) =
      MovingAttachmentRotation.sectionRotate x a L hL (digits a.scaleIndex)
        (MovingCellSections.curry x (A a v))

variable (D : OccupiedReserve x p n C τ)

private abbrev J (a : Cell) : Iso (E c n a) x.H := D.attachment a

private theorem attachment_momentum (a : Cell) {U : Set Space3} (hU : MeasurableSet U)
    (v : (E c n a).E) :
    J D a (MovingAttachmentMomentum.input (momentumPreimage_measurable (c := c) hU) v) =
      x.F.charge.P (Prod.snd ⁻¹' U) (J D a v) := by
  rw [← BindingFirstCopies.momentum_cut_eq x U]
  cases D with
  | original D =>
    simp only [J, OccupiedReserve.attachment]
    unfold MovingRowSet.attachment
    by_cases ha : GlobalTableSpectrum.floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · rw [dite_eq_left ha]
      let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, ha.2⟩
      let F := D.supply.family a.scaleIndex ha.1
      let margin := D.supply.margin a ha.1
      let ordered := MovingPhysicalBlocks.raw_blocks (first := GlobalTableSpectrum.floor n)
        x F a' (digits_pos _) margin (D.supply.start.trans ha.1)
      exact MovingAttachmentMomentum.attach_cut x F a' (digits_pos _) margin ordered
        (momentumPreimage_measurable (c := c) hU) v
    · rw [dite_eq_right ha]
      exact (map_zero (RowMomentum.cut x (momentumPreimage c U))).symm
  | marked T =>
    have h := PrivateRadix.state_input_momentum (digits_pos a.scaleIndex)
      (PrivateSchedule.positive T.schedule a.scaleIndex)
      (momentumPreimage_measurable (c := c) hU) v
    exact (congrArg (PrivateMovingRows.attachment T.schedule a) h).trans
      (PrivateMovingSymmetry.cut T.schedule a (momentumPreimage_measurable (c := c) hU)
        (OccupiedReserve.reindex T a v))

private theorem attachment_sign (a : Cell) (v : (E c n a).E) :
    J D a (MovingAttachmentSign.input v) = x.θ.boundary.symmetry.sign (J D a v) := by
  cases D with
  | original D =>
    simp only [J, OccupiedReserve.attachment]
    unfold MovingRowSet.attachment
    by_cases ha : GlobalTableSpectrum.floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · rw [dite_eq_left ha]
      let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, ha.2⟩
      let F := D.supply.family a.scaleIndex ha.1
      let margin := D.supply.margin a ha.1
      have h10 := D.supply.start.trans ha.1
      let ordered := MovingPhysicalBlocks.raw_blocks (first := GlobalTableSpectrum.floor n)
        x F a' (digits_pos _) margin h10
      exact MovingAttachmentSign.attach_sign x F a' (digits_pos _) margin h10 ordered v
    · rw [dite_eq_right ha]
      exact (map_zero x.θ.boundary.symmetry.sign).symm
  | marked T =>
    have h := PrivateRadix.state_input_sign (digits_pos a.scaleIndex)
      (PrivateSchedule.positive T.schedule a.scaleIndex) v
    exact (congrArg (PrivateMovingRows.attachment T.schedule a) h).trans
      (PrivateMovingSymmetry.sign T.schedule a (OccupiedReserve.reindex T a v))

private theorem attachment_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (a : Cell) (v v' : (E c n a).E)
    (hv : MovingCellSections.curry x v' =
      MovingAttachmentRotation.sectionRotate x a L hL (digits a.scaleIndex)
        (MovingCellSections.curry x v)) :
    J D a v' = x.F.boost L (J D a v) := by
  cases D with
  | original D =>
    simp only [J, OccupiedReserve.attachment]
    unfold MovingRowSet.attachment
    by_cases ha : GlobalTableSpectrum.floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · rw [dite_eq_left ha]
      let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, ha.2⟩
      let F := D.supply.family a.scaleIndex ha.1
      let margin := D.supply.margin a ha.1
      let ordered := MovingPhysicalBlocks.raw_blocks (first := GlobalTableSpectrum.floor n)
        x F a' (digits_pos _) margin (D.supply.start.trans ha.1)
      exact MovingAttachmentRotation.attach_rotate x F a' (digits_pos _) margin L hL ordered v v' hv
    · rw [dite_eq_right ha]
      exact (map_zero (x.F.boost L)).symm
  | marked T =>
    exact PrivateMovingSymmetry.rotate T.schedule a L hL (OccupiedReserve.reindex T a v)
      (OccupiedReserve.reindex T a v')
      (PrivateRadixRotation.sectionRotate_state x a (digits_pos a.scaleIndex)
        (PrivateSchedule.positive T.schedule a.scaleIndex) L hL v v' hv)

variable (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

private theorem map_good (T : Op x.H)
    (hT : ∀ a v, J D a (A a (T v)) = T (J D a (A a v))) (j : ℕ) (v : x.H.E) :
    good D A hA j (T v) = T (good D A hA j v) := by
  apply (good_hasSum D A hA j (T v)).unique
  refine ((good_hasSum D A hA j v).mapL T).congr_fun ?_
  intro a
  split_ifs
  · exact hT a v
  · exact (map_zero T).symm

private def mateEquiv : Cell ≃ Cell where
  toFun := Cell.mate
  invFun := Cell.mate
  left_inv a := by cases a; simp [Cell.mate]
  right_inv a := by cases a; simp [Cell.mate]

private theorem mate_good (hCov : AnalysisCovariance A) (j : ℕ) (v : x.H.E) :
    good D A hA j (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (good D A hA j v) := by
  let T := RowMate.mateOp x.θ.boundary.symmetry
  have h := mateEquiv.hasSum_iff.mpr (good_hasSum D A hA j (x.θ.boundary.symmetry.mate v))
  apply h.unique
  refine ((good_hasSum D A hA j v).mapL T).congr_fun ?_
  intro a
  change (if a.dyad = j then J D a.mate (A a.mate (x.θ.boundary.symmetry.mate v)) else 0) =
    T (if a.dyad = j then J D a (A a v) else 0)
  split_ifs
  · rw [hCov.mate]
    exact D.mate_attachment a (A a v)
  · exact (map_zero T).symm

/-- The full dyadic synthesis intertwines the original four ambient actions. -/
theorem covariance (hCov : AnalysisCovariance A) (j : ℕ) :
    QG.Canonical.EmissionCovariance.Data (x := x) (good D A hA j) where
  momentum U hU := by
    change good D A hA j * x.F.charge.P (Prod.snd ⁻¹' U) =
      x.F.charge.P (Prod.snd ⁻¹' U) * good D A hA j
    apply ContinuousLinearMap.ext
    intro v
    apply map_good D A hA _ ?_ j v
    intro a w
    rw [hCov.momentum U hU]
    exact attachment_momentum D a hU (A a w)
  scalar v := by
    change good D A hA j (unitaryOp x.θ.boundary.symmetry.sign v) =
      unitaryOp x.θ.boundary.symmetry.sign (good D A hA j v)
    apply map_good D A hA _ ?_ j v
    intro a w
    change J D a (A a (x.θ.boundary.symmetry.sign w)) = x.θ.boundary.symmetry.sign (J D a (A a w))
    rw [hCov.scalar]
    exact attachment_sign D a (A a w)
  mate := mate_good D A hA hCov j
  rotation L hL v := by
    change good D A hA j (unitaryOp (x.F.boost L) v) =
      unitaryOp (x.F.boost L) (good D A hA j v)
    apply map_good D A hA _ ?_ j v
    intro a w
    exact attachment_rotation D L hL a (A a w) (A a (x.F.boost L w)) (hCov.rotation L hL a w)

end QG.Scalar.Binding.OccupiedActions
