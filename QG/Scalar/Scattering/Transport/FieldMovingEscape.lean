import QG.Scalar.Scattering.Shifts.FieldShiftCompletion
import QG.Scalar.Scattering.Transport.FieldMovingLevels
import QG.Scalar.Scattering.Transport.FieldMovingDefect
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

/-! Cut action of the occupied displacement before true-price registration. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}

/-- The old image and full late head supply the cut action of the physical moving completion. -/
theorem FieldCutAction.physicalMoving (D : QG.Scalar.Binding.MovingPhysicalInstallation.Data p P Q lower)
    (hI : FieldCutAction x D.image) (hQ : FieldCutAction x (fieldCutLevelSum Q)) :
    FieldCutAction x (unitaryOp (QG.Scalar.Binding.MovingCompletion.unitary D.completion) - 1) := by
  have hOldSum (v : x.H.E) : HasSum (fun j => D.old.level 0 j v) (D.image v) := by
    simpa only [QG.Scalar.Binding.MovingPhysicalLevels.head_eq p .old lower D.oldHeads D.oldApart] using D.imageSum v
  have hOld : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.old.level a.1 a.2)) :=
    FieldCutAction.shiftLevels D.old D.image hOldSum hI
      (FieldCutAction.of_movingLevels p .old lower D.oldHeads D.oldApart)
  have hLate : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.late.level a.1 a.2)) := by
    refine FieldCutAction.levelSum_head_tail (fun a : ℕ × ℕ => D.late.level a.1 a.2)
      (fun a => D.late.projection a.1 a.2) D.late.apart ?_
      (FieldCutAction.of_movingLevels p .late lower D.lateHeads D.lateApart)
    change FieldCutAction x (fieldCutLevelSum (D.late.level 0))
    rw [show D.late.level 0 = Q from funext
      (QG.Scalar.Binding.MovingPhysicalLevels.head_eq p .late lower D.lateHeads D.lateApart)]
    exact hQ
  let E := D.completion
  exact FieldCutAction.of_shifts E.image E.head E.project E.headNorm E.old E.late
    (QG.Scalar.Binding.MovingPhysicalLevels.physicalIntertwining p .old lower D.oldHeads D.oldApart)
    (QG.Scalar.Binding.MovingPhysicalLevels.physicalIntertwining p .late lower D.lateHeads D.lateApart)
    E.oldSum E.lateSum hOld hLate

/-- A pointwise reserve decomposition of the old heads supplies the cut action of the old image. -/
theorem FieldCutAction.reserveMoving (D : QG.Scalar.Binding.MovingPhysicalInstallation.Data p P Q lower)
    (hQ : FieldCutAction x (fieldCutLevelSum Q)) (H : QG.Scalar.Binding.MovingPhysicalLevels.Heads x Q)
    (M : Op x.H) (R : ℕ → Op x.H) (hM : FieldCutAction x M)
    (hsplit : ∀ j v, (1 - M : Op x.H) (P j v) = QG.Scalar.Binding.OccupiedBank.reserve p H j (R j v)) :
    FieldCutAction x (unitaryOp (QG.Scalar.Binding.MovingCompletion.unitary D.completion) - 1) := by
  have hsum (v : x.H.E) : HasSum (fun j => QG.Scalar.Binding.OccupiedBank.reserve p H j (R j v))
      ((1 - M : Op x.H) (D.image v)) :=
    ((D.imageSum v).mapL (1 - M)).congr_fun (fun j => (hsplit j v).symm)
  exact FieldCutAction.physicalMoving D (FieldCutAction.oldImage p H M D.image R hM hsum) hQ

end QG.Scalar.Scattering
