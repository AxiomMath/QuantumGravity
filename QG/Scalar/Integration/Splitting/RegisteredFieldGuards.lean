import QG.Scalar.Integration.Splitting.RegisteredConversionGate
import QG.Scalar.Integration.Splitting.RegisteredSubtractionMiddle
import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Field action of the physical diagonal factors in the registered colours. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outerSubtractionObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem shell_event_action (c : Constants) (A : ShellObservable ℝ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      ((A.spectral completedSectors).P {1}) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun k => if A.value n k ∈ ({1} : Set ℝ) then 1 else 0, fun v => ?_⟩
  filter_upwards [A.spectral_event completedSectors {1} (measurableSet_singleton 1) n v] with k hk
  change completedSectors.wave n ((A.spectral completedSectors).P {1} v) k =
    (if A.value n k ∈ ({1} : Set ℝ) then (1 : ℂ) else 0) • completedSectors.wave n v k
  rw [hk]
  split_ifs <;> simp only [one_smul, zero_smul]

/-- Bounded energy multipliers preserve the field families. -/
theorem energy_bounded_action (c : Constants) {f : ℝ → ℂ} (hf : IsBoundedBorel f) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) ((base c).F.energy.bounded f) := by
  apply fieldFamilies_diagonal
  intro n
  exact ⟨fun k => f (freeTotal c.hbar k).1, fock_energy_bounded_wave (base c).F hf n⟩

/-- The selected visible carrier acts on the field closure. -/
theorem visible_action (c : Constants) (visible j : ℕ) (stage : ℕ → ℕ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (outerVisibleCarrierProjection completedSectors c visible j stage) :=
  shell_event_action c (outerVisibleCarrierObservable c visible j stage) out

/-- The outer subtraction projection acts on the field closure. -/
theorem subtraction_action (c : Constants) (visible : ℕ) (B price : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (outerSubtractionProjection completedSectors c visible B price) :=
  shell_event_action c (outerSubtractionObservable c visible B price) out

/-- The middle guard combines the subtraction projection with its energy band. -/
theorem middle_action (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (RegisteredSubtraction.middle c visible stage j) :=
  (subtraction_action c visible (r j) ((stage j : ℝ)^(-3/4 : ℝ)) out).mul
    (fieldFamilies_energy (base c) (show MeasurableSet (RegisteredSubtraction.band c j) from
      measurableSet_Icc) out)

/-- The conversion gate acts by its original physical shell indicator. -/
theorem gate_action (c : Constants) (B price : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (RegisteredConversionGate.gate c B price) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun k => if RegisteredConversionGate.eligible c B price k then 1 else 0, fun v => ?_⟩
  filter_upwards [RegisteredConversionGate.gate_wave c B price n v] with k hk
  change completedSectors.wave n (RegisteredConversionGate.gate c B price v) k =
    (if RegisteredConversionGate.eligible c B price k then (1 : ℂ) else 0) •
      completedSectors.wave n v k
  rw [hk]
  split_ifs <;> simp only [one_smul, zero_smul]


end QG.Scalar.Integration.RegisteredSplitting
