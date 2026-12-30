import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Scattering.RegisteredBookPair
import QG.Scalar.Measurements.Laboratory.LaboratoryField
import QG.Scalar.Measurements.Laboratory.Theorem6

/-! Theorem 6 for arbitrary positive physical constants. Keep the
actual registration and experiment for use before existential projection. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Paths Witness Boson QG.Scalar.Integration
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Use the two momentum probes after the blank. The laboratory uses
the same scalar identification, signed evolution and Einstein chart
as the opening and terminal calibration measurements. -/
theorem exists_laboratory_registration (c : Constants) :
    ∃ (r : Registration c) (P Q : ℕ → JointPrice) (lab : ElementaryPlan c P Q),
      QG.Scalar.Laboratory.NewtonRegistration r.field r.factors (r.D.background r.F r.p r.o) r.D.S completedSectors ∧
      lab.Installed r := by
  obtain ⟨D₀⟩ := exists_registeredSlab c zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨D, _, S, _, _, _, _, tables⟩ := laboratory_family c D₀ pairSchedule
  obtain ⟨sched, _⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration (τ := 1/2048) (by norm_num) le_rfl Nat.succ
  obtain ⟨_, _, _, F, P, Q, lab, _, _, _, _, applyCuts⟩ := (tables sched).exists
  let pulse (p : Test) : Probe := fun _ => ⟨momentumPulse p, momentum_shift_zero p⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse QG.Scalar.Laboratory.calibrationInner, pulse QG.Scalar.Laboratory.calibrationOuter]
  let requests : Grants := fun _ _ _ => False
  let p := (registeredPlans F Nat.succ (fun j => j+2)).1
  let o := operating S F ps requests .final
  exact ⟨registered D F p o, P, Q, lab, (applyCuts Nat.succ (fun j => j+2) ps requests).2.2⟩

/-- A gravitating laboratory and timelike communication, including
the resolved stress comparisons on the same experimental shots. -/
theorem theorem6 (c : Constants) :
    ∃ (x : Realized c) (w : Field x), Canonical.Laboratory w := by
  obtain ⟨r, _, _, _, _, h⟩ := exists_laboratory_registration c
  exact ⟨r.x, r.field, h.conclusions.1⟩

end QG.Scalar.Measurements.Laboratory
