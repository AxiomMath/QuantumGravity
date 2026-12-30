import QG.Scalar.Fields.Newton.Activation.ShortPaidWait
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Laboratory.NewtonLocalFamily
import QG.Scalar.Laboratory.NewtonOpening
import QG.Scalar.Scattering.RegisteredBookPair

/-! Theorem 7 at arbitrary positive physical constants. The scalar
realization, calibrated field, solved Einstein background and path
experiment are chosen together, before any native commands. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness QG.Scalar.Integration
open RegisteredEnergyOrigin (Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

/-- Take the two prescribed momentum readings after the blank.
The family also permits arbitrary probe lists and candidate
availability, with fixed maps and chart, by newton_local_family. -/
theorem exists_newton_registration (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x) (e : Canonical.Background x)
      (T : History → Tangent) (S : Sectors x.H), NewtonRegistration w f e T S := by
  obtain ⟨D₀⟩ := exists_registeredSlab c zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨D, _, S, _, _, _, _, tables⟩ := newton_local_family c D₀ pairSchedule
  obtain ⟨sched, _⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration (τ := 1/2048) (by norm_num) le_rfl Nat.succ
  obtain ⟨_, _, _, _, available⟩ := tables sched
  obtain ⟨_, _, _, _, F, _, _, _, allCuts⟩ := available.exists
  let pulse (p : Test) : Probe := fun _ => ⟨momentumPulse p, momentum_shift_zero p⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse calibrationInner, pulse calibrationOuter]
  let requests : Grants := fun _ _ _ => False
  let p := (registeredPlans F Nat.succ (fun j => j+2)).1
  let o := RegisteredEnergyOrigin.operating S F ps requests .final
  exact ⟨D.final F p o, D.field F p o, D.factors F p o, D.background F p o, D.S,
    completedSectors, (allCuts Nat.succ (fun j => j+2) ps requests).2.2⟩

/-- Use the affine kick at 1/L for the moving core and the centred
generator on the four charts for the price of the perturbed wait. -/
theorem NewtonRegistration.gateLimits {c : Constants} {x : Realized c}
    {w : Field x} {f : Factors x} {e : Canonical.Background x}
    {T : History → Tangent} {S : Sectors x.H} (h : NewtonRegistration w f e T S) :
    ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R := by
  have hs : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [h.boundary]
    rfl
  intro l
  filter_upwards [Fields.short_paid_wait h.assigned h.orders w e S (lateShear c) whiteBasis
    h.boundary hs h.kicks h.upper h.momentum l] with r paid R
  obtain ⟨_, _, resets⟩ := paid
  exact (resets R).choose_spec.1

/--  Use the affine and terminal RMS readings of this registration for both calibrations,
and its controlled value and ordered power bounds for the complete family of perturbed
gates. -/
theorem measured_entanglement (c : Constants) :
    ∃ (x : Realized c) (w : Field x), MeasuredG w c.G ∧ Canonical.Entanglement w c.G := by
  obtain ⟨x, w, f, e, T, S, h⟩ := exists_newton_registration c
  have measured := newton_calibration_of_kicks_and_terminal_rms w e h.kicks h.terminal
  exact ⟨x, w, measured.1, entanglement_of_gateLimits measured h.gateLimits⟩

/-- The frozen gravitational generation of entanglement conclusion. -/
theorem theorem7 (c : Constants) :
    ∃ (x : Realized c) (w : Field x), Canonical.Entanglement w c.G := by
  obtain ⟨x, w, _, entangled⟩ := measured_entanglement c
  exact ⟨x, w, entangled⟩

end QG.Scalar.Laboratory
