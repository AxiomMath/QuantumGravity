import QG.Scalar.Fields.Newton.Spin.NewtonPairedColumn
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! A single polarization of the fitted Taylor list. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialNonlinearSpinKernel_continuous trialNonlinearSpinKernel_support
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private trialPairedTaylorFockTerm trialPairedTaylorDensity_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

set_option autoImplicit false
set_option maxRecDepth 4096

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp

variable {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)

/-- The paired Taylor value in the original order of the signed slots. -/
def newtonTaylorPair : {f : Amp // Amplitude f} → ℂ :=
  newtonPairedValue c hR
    (fun d e => (trialNonlinearSpinKernel_continuous hg hc hθ'm hθ hθ' hS ε A
      hgi hθc hD hSupp c d e).measurable)
    (trialPairedTaylorDensity_bound (c := c) hg hc hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A).choose_spec.2
    (trialNonlinearSpinKernel_support hg hc hθ'm hθ hθ' hS ε A hIn c)

variable (j : ℕ) (hV : ∀ k, θ k ≠ 0 → k ∈ trialPhysicalAnnulus c j 1)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)

local notation "ann" => trialPhysicalAnnulus_measurable c j 1
local notation "window" => trialAnnularEnergyWindow j a

set_option maxHeartbeats 800000 in
include hV ha hSupport in
theorem newton_taylor_pair :
    NewtonWickColumn c j a
      (fun x _ hr => trialPairedTaylorFockTerm x ann hg hc hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hB window ε A)
      (newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn ε A) := by
  unfold trialPairedTaylorFockTerm newtonTaylorPair
  apply newton_paired_wick_column c j hR _ _ _
    (trialNonlinearSpinKernel_continuous hg hc hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c)
    _ ha hB hSupport
  intro d e z hz
  obtain ⟨h₁,h₂⟩ := trialLocalizedNonlinearCoeff_support hg hc hθ'm hθ hθ' hS ε A c d e z.1 z.2 hz
  exact ⟨fun i => hV _ (h₁ i),fun i => hV _ (h₂ i)⟩

end QG.Scalar.Fields
