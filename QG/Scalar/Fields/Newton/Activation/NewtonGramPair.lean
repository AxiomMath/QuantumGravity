import QG.Scalar.Fields.Newton.Spin.NewtonTaylorPair
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramGuard
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalGuardBound

/-! The removal Grams and the Taylor guard as paired columns. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialEnergyPairSignature from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialTripleKernel_const from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalGuardBound
open private trialGuardFockSeries_eq_cartesian trialWindowedCartesianFockSeries_congr_kernel
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramGuard

set_option autoImplicit false
set_option maxRecDepth 8192

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp

variable {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

local notation "ε" => trialEnergyPairSignature

/-- The scalar of a removal Gram uses the unique surviving polarization. -/
def newtonGramPair : {f : Amp // Amplitude f} → ℂ :=
  newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn ε
    (trialSignatureProject [1,0] ε (trialWeightedForm hw hwC))

variable (j : ℕ) (hV : ∀ k, θ k ≠ 0 → k ∈ trialPhysicalAnnulus c j 1)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)

local notation "ann" => trialPhysicalAnnulus_measurable c j 1
local notation "window" => trialAnnularEnergyWindow j a

set_option maxHeartbeats 1200000 in
include hV ha hSupport in
theorem newton_gram_pair (hw₀ : ∀ k, w k ∈ Icc 0 M) :
    NewtonWickColumn c j a
      (fun x _ hr => trialWeightedGramWindowed x ann hg hθc hθ'm hθ hθ' hgi hD hSupp
        hR hIn hr hB window hw hwC)
      (newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hw hwC) := by
  simp_rw [trialWeightedGramWindowed_eq_pairedTaylor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀]
  exact newton_taylor_pair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn ε
    (trialSignatureProject [1,0] ε (trialWeightedForm hw hwC)) j hV ha hB hSupport

set_option maxHeartbeats 1400000 in
include hgi in
private theorem constant_guard (x : Realized c) {r : ℝ} (hr : 1 ≤ r) {β : ℝ} (hβ : 0 ≤ β) :
    let W := trialAnnularCountWindow x.F ann window r
    W * trialGuardFockSeries x.F ann c β hg hc hθ'm hD hSupp hθ hθ' hR hIn hr hB 0 * W =
      trialWeightedGramWindowed x ann hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hr hB
        window (w := fun _ => β) measurable_const (W := β) (fun _ => (abs_of_nonneg hβ).le) := by
  intro W
  rw [trialGuardFockSeries_eq_cartesian x ann hg hθc hθ'm hθ hθ' hD hSupp hR hIn hr hB β 0]
  unfold trialWeightedGramWindowed
  symm
  exact trialWindowedCartesianFockSeries_congr_kernel x ann hR hr hB window _ _ _ _ _ _
    (trialTripleKernel_const c g θ θ' β) 0

set_option maxHeartbeats 1400000 in
include hV ha hSupport in
theorem newton_guard_pair {β : ℝ} (hβ : 0 ≤ β) :
    NewtonWickColumn c j a
      (fun x r hr =>
        let W := trialAnnularCountWindow x.F ann window r
        W * trialGuardFockSeries x.F ann c β hg hc hθ'm hD hSupp hθ hθ' hR hIn hr hB 0 * W)
      (newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
        (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le)) := by
  have h := newton_gram_pair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
    (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le)
    j hV ha hB hSupport (fun _ => ⟨hβ,le_rfl⟩)
  simp_rw [← constant_guard c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn j hB _ _ hβ] at h
  exact h

end QG.Scalar.Fields
