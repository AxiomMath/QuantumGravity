import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActive

/-! Exterior events through the two selected signs of the Newton subtraction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private shell_subtraction_signed_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtraction

/-- Once the hidden floor reaches the active cutoff, both signs of each
selected subtraction preserve every exterior patch event. -/
theorem sharp_patch_subtraction (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a C B : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool)
      (s : Schedule) {T : Bool → ℕ → Op completedHilbert}
      {V : Unitary completedHilbert completedHilbert},
    FromRows c s visible first (fun j => W.stage (r j))
      Y.K (Y.A t) (nearTest c g dist) T C B V →
    0 < B →
    ShiftPreserves c (shellSubtractionActiveFrequency c) V ∧
      ShiftPreserves c (shellSubtractionActiveFrequency c) V.symm := by
  filter_upwards [shell_subtraction_newton_exterior_events c] with visible hEvents
  intro N j₀ first ε Ec δ a C B W cube Z Y g dist t s T V hRows hB
  have hHousing : housingSectors (base c) = completedSectors :=
    impulse_housing_eq (base c) completedSectors rfl
  have hComm (P : SpinShellObservable Prop)
      (hP : ShiftExterior c (shellSubtractionActiveFrequency c) P) :
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) V := by
    have hOutside := hEvents (first := first) Y g dist t P hP.1 (fun hU => hP.2.1 hU)
    have h := shell_subtraction_signed_event hRows hB hOutside true
      (measurableSet_singleton True).compl
    rw [hHousing] at h
    exact h
  exact ⟨ShiftPreserves.of_commutes hComm, ShiftPreserves.symm_of_commutes hComm⟩

end QG.Scalar.Dynamics.Radiation
