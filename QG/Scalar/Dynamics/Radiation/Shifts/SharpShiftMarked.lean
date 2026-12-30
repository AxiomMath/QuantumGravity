import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftClock
import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily

/-! Clock enclosures from the registered marked source and image levels. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private late_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}

abbrev markedMoving (O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)) :
    QG.Scalar.Binding.MovingCompletion.Data completedHilbert :=
  (QG.Scalar.Binding.OccupiedColumn.Reserve.shifts (QG.Scalar.Binding.OccupiedReserve.marked T) O.analyse O.budget
    O.heads O.actions O.covariance O.lateApart).completion

theorem Enclosures.marked_clock (R : ShiftRows c) {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (A : QG.Scalar.Integration.Marked.Opening O) (P : QG.Scalar.Integration.PrincipalFactors c) (V : Unitary completedHilbert completedHilbert)
    {B₀ : ℝ} (hB : 1 ≤ B₀)
    (hl : ∀ j v, Supported (base c) (V ((markedMoving O).late.level 0 j v)) (R.Window B₀ j))
    (ht : ∀ j v, Supported (base c)
      (V ((QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels A.sources true).level 0 j v)) (R.Window B₀ j)) :
    R.Enclosures ((V.symm.trans (QG.Scalar.Microscopic.PhysicalClockFactor.unitary (A.clock P))).trans V) := by
  refine Enclosures.clock (A.clock P) V hB ?_ ?_
  · intro j v
    have hLate : (markedMoving O).late.level 0 j = O.Q j :=
      late_eq (QG.Scalar.Binding.OccupiedColumn.Reserve.shifts (QG.Scalar.Binding.OccupiedReserve.marked T) O.analyse O.budget
        O.heads O.actions O.covariance O.lateApart) j
    have hClock : QG.Scalar.Microscopic.PhysicalClockFactor.Q (A.clock P) j = O.Q j := (A.heads P j).1
    have hSource : (markedMoving O).late.level 0 j v = QG.Scalar.Microscopic.PhysicalClockFactor.Q (A.clock P) j v :=
      DFunLike.congr_fun (hLate.trans hClock.symm) v
    exact hSource ▸ hl j v
  · intro j v
    let y := A.bank.head (((A.clock P).defect j).second v)
    have hImage : QG.Scalar.Microscopic.PhysicalClockFactor.image (A.clock P) j v = y :=
      QG.Scalar.Microscopic.PhysicalClockFactor.image_apply (A.clock P) j v
    have hTarget : (QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels A.sources true).level 0 j y = y :=
      (A.clock P).targetHead j v
    exact (hTarget.trans hImage.symm) ▸ ht j y

end QG.Scalar.Dynamics.Radiation.ShiftRows
