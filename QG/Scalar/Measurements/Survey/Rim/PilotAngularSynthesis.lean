import QG.Canonical.PilotSettings
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointTensorGram

/-! Angular localization of the two-slot synthesis of the pilot columns. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private normAmp_add_bound from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false

/-- The position and momentum witnesses combine in the same angular band.
The error is controlled by the norm of the actual quadrature vector. -/
theorem pilotAngularSynthesis {ι : Type} [Fintype ι] {H : Harmonics}
    {A : Annulus} {ε : ℝ} (hε : 0 ≤ ε) (q p : ι → Amp) (v : ι → Bool → ℝ)
    (hq : ∀ j, angularTail H ε A (q j)) (hp : ∀ j, angularTail H ε A (p j)) :
    angularTail H (4 * ε * Real.sqrt (Fintype.card ι : ℝ) * ‖grazingQuadratureVector v‖)
      A (PilotSettings.synthesis q p v) := by
  obtain ⟨cq, hqApprox, hqError, hqBound⟩ :=
    grazingAngularTail_sum H A q (fun j => v j false) hε hq
  obtain ⟨cp, hpApprox, hpError, hpBound⟩ :=
    grazingAngularTail_sum H A p (fun j => v j true) hε hp
  have hscale : 0 ≤ ε * Real.sqrt (Fintype.card ι : ℝ) :=
    mul_nonneg hε (Real.sqrt_nonneg _)
  refine ⟨cq + cp, ?_⟩
  change Amplitude (bandApproximation H A (cq + cp)) ∧
    Amplitude (PilotSettings.synthesis q p v - bandApproximation H A (cq + cp)) ∧
    normAmp (PilotSettings.synthesis q p v - bandApproximation H A (cq + cp)) ≤ _
  rw [map_add, PilotSettings.synthesis, Finset.sum_add_distrib, add_sub_add_comm]
  refine ⟨amplitude_add hqApprox hpApprox, amplitude_add hqError hpError, ?_⟩
  calc
    _ ≤ _ := normAmp_add_bound hqError hpError
    _ ≤ _ := add_le_add hqBound hpBound
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (grazingSlotNorm_le_quadrature v false) hscale)
      (mul_le_mul_of_nonneg_left (grazingSlotNorm_le_quadrature v true) hscale)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
