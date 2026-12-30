import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily
import QG.Scalar.Scattering.Transport.FieldBindingEscape
import QG.Scalar.Scattering.Transport.FieldMovingEscape
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedInverseRead

/-! The physical binding and occupied displacements on the marked table.
Only the field cut of the selected late projection is supplied. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.MovingVacancyGeometry (defectReference)
open Scattering (FieldCutAction fieldCutLevelSum)
open QG.Scalar.Binding.OccupiedColumn.Reserve (column shifts)
open QG.Scalar.Binding.OccupiedBlocks (oldProjector)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}

/-- The complement of the moving projector on the actual old head is
the same scalar reserve that appears in the full inverse column. -/
private theorem oldProjector_defect
    {D : QG.Scalar.Binding.OccupiedReserve (elementaryInputs c).witness radiusCalibration n C τ}
    (O : RegisteredReserveInputs D) (j : ℕ) (v : completedHilbert.E) :
    let V := column (x := (elementaryInputs c).witness) (n := n)
      D O.analyse O.budget (Q := O.Q) O.heads
    (1 - D.fixed.moving : Op (elementaryInputs c).witness.H) (oldProjector V j v) =
      QG.Scalar.Binding.OccupiedBank.reserve radiusCalibration O.heads j (((V j).root * (V j).second.adjoint) v) := by
  intro V
  let w := (V j).second.adjoint v
  have h := QG.Scalar.Binding.OccupiedColumn.Reserve.inverse_defect
    (x := (elementaryInputs c).witness) (p := radiusCalibration) (n := n)
    D O.analyse O.budget (Q := O.Q) O.heads O.actions O.covariance O.lateApart j w
  have hi := QG.Scalar.Binding.OccupiedColumn.Reserve.inverse
    (x := (elementaryInputs c).witness) (p := radiusCalibration) (n := n)
    D O.analyse O.budget (Q := O.Q) O.heads O.actions O.covariance O.lateApart j w
  rw [hi] at h
  exact h

variable {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} (O : RegisteredReserveInputs (.marked T))

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- The binding and occupied displacement actions use the same physical
table and just the field cut of the selected late head sum. -/
theorem RegisteredReserveInputs.markedEscape (hQ : FieldCutAction X (fieldCutLevelSum O.Q)) :
    FieldCutAction X ((show Op (X).H from unitaryOp (QG.Scalar.Binding.PrivateBinding.bind T).map) - 1) ∧
      FieldCutAction X ((show Op (X).H from unitaryOp O.occupied.map) - 1) := by
  refine ⟨?_, ?_⟩
  · exact Scattering.FieldCutAction.physicalBinding (x := X) (p := radiusCalibration) (j := n)
      T.fixed T.symmetries T.headApart
  · let D : QG.Scalar.Binding.OccupiedReserve X radiusCalibration n S.C τ := .marked T
    let V := column (x := X) (p := radiusCalibration) (n := n)
      D O.analyse O.budget (Q := O.Q) O.heads
    let Y : QG.Scalar.Binding.MovingPhysicalInstallation.Data (x := X) radiusCalibration
        (oldProjector V) O.Q (defectReference radiusCalibration) :=
      shifts (x := X) (p := radiusCalibration) (n := n)
        D O.analyse O.budget (Q := O.Q) O.heads O.actions O.covariance O.lateApart
    let R (j : ℕ) : Op (X).H := (V j).root * (V j).second.adjoint
    have hsplit (j : ℕ) (v : (X).H.E) :
        (1 - T.fixed.moving : Op (X).H) (oldProjector V j v) =
          QG.Scalar.Binding.OccupiedBank.reserve radiusCalibration O.heads j (R j v) :=
      oldProjector_defect (D := D) O j v
    have hM : FieldCutAction X T.fixed.moving :=
      Scattering.FieldCutAction.movingInput (x := X) (p := radiusCalibration) (first := n) T.fixed
    have hMove := Scattering.FieldCutAction.reserveMoving (x := X) (p := radiusCalibration)
      (P := oldProjector V) (Q := O.Q) (lower := defectReference radiusCalibration)
      Y hQ O.heads T.fixed.moving R hM hsplit
    have hOcc : O.occupied.map = QG.Scalar.Binding.MovingCompletion.unitary Y.completion := rfl
    rw [hOcc]
    exact hMove

namespace Marked.Opening

/-- The two displacement inputs to physical placement on the chosen
factor family, before either cut registration. -/
theorem fieldCutDisplacements {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    (hQ : FieldCutAction X (fieldCutLevelSum O.Q)) :
    let F := L.family H P
    FieldCutAction X ((show Op (X).H from unitaryOp F.binding.map) - 1) ∧
      FieldCutAction X ((show Op (X).H from unitaryOp F.occupied.map) - 1) := by
  dsimp only
  obtain ⟨_, _, hb, ho, _, _⟩ := L.family_maps H P
  rw [hb, ho]
  exact O.markedEscape hQ

end Marked.Opening
end QG.Scalar.Integration
