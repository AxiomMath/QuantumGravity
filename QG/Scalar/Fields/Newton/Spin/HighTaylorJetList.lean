import QG.Scalar.Fields.Newton.Spin.HighPairedJet
import QG.Scalar.Fields.Newton.Spin.HighWickJetSum

/-! The signed jets of the weighted Gram and the guarded Taylor list. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private trialEnergyPairSignature from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private trialWeightedForm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialPairedTaylorFockTerm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum
open private trialNonlinearSpinKernel_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearFockSeries
open private constant_guard from QG.Scalar.Fields.Newton.Activation.NewtonGramPair

set_option autoImplicit false
set_option maxRecDepth 8192

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp
local notation "val" => newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn

variable {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

variable (j : ℕ) (hV : ∀ k, θ k ≠ 0 → k ∈ trialPhysicalAnnulus c j 1)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)

local notation "x" => RadialRegistration.base c
local notation "ann" => trialPhysicalAnnulus_measurable c j 1
local notation "window" => trialAnnularEnergyWindow j a
local notation "ε₀" => trialEnergyPairSignature

set_option maxHeartbeats 1200000 in
include hV ha hSupport in
private theorem high_taylor_pair_jet {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n) :
    HighWickJet c j a
      (fun _ hr => trialPairedTaylorFockTerm x ann hg hc hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hB window ε A)
      (val ε A) := by
  unfold trialPairedTaylorFockTerm newtonTaylorPair
  apply high_paired_wick_jet c j hR _ _ _
    (trialNonlinearSpinKernel_continuous hg hc hθ'm hθ hθ' hS ε A hgi hθc hD hSupp c)
    _ ha hB hSupport
  intro d e z hz
  obtain ⟨h₁,h₂⟩ := trialLocalizedNonlinearCoeff_support hg hc hθ'm hθ hθ' hS ε A c d e z.1 z.2 hz
  exact ⟨fun i => hV _ (h₁ i),fun i => hV _ (h₂ i)⟩

set_option maxHeartbeats 1200000 in
include hV ha hSupport in
/-- The weighted Gram uses the signed jet of its unique paired polarization. -/
theorem high_gram_jet (hw₀ : ∀ k, w k ∈ Icc 0 M) :
    HighWickJet c j a
      (fun _ hr => trialWeightedGramWindowed x ann hg hθc hθ'm hθ hθ' hgi hD hSupp
        hR hIn hr hB window hw hwC)
      (newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hw hwC) := by
  have hOperator := funext fun (r : ℝ) => funext fun (hr : 1 ≤ r) =>
    trialWeightedGramWindowed_eq_pairedTaylor x ann hg hθc hθ'm hθ hθ' hgi hD hSupp
      hR hIn hr hB window hw hwC hw₀
  rw [hOperator, newtonGramPair]
  exact high_taylor_pair_jet c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn j hV ha hB hSupport
    ε₀ (trialSignatureProject [1,0] ε₀ (trialWeightedForm hw hwC))

set_option maxHeartbeats 1400000 in
include hV ha hSupport in
/-- The guarded physical Taylor operator has the signed jet of the same
guard value plus the sum of its paired polarization values. -/
theorem high_taylor_jet_list {β : ℝ} (hβ : 0 ≤ β) (ps : List TrialRealTaylorTerm) :
    HighWickJet c j a
      (fun _ hr => trialRealTaylorWickSum x ann hg hc hθ'm hθ hθ' hS hgi hθc
        hD hSupp hR hIn hr hB window β ps)
      (newtonTaylorList c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hβ ps) := by
  have hList := high_wick_polarizations (c := c) (j := j) (a := a)
    (fun {_} ε A _ hr => trialPairedTaylorFockTerm x ann hg hc hθ'm hθ hθ' hS hgi hθc
      hD hSupp hR hIn hr hB window ε A)
    (fun {_} ε A => val ε A)
    (fun {_} ε A => high_taylor_pair_jet c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn j hV ha hB hSupport ε A) ps
  have hGuard := high_gram_jet c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn
    (w := fun _ => β) measurable_const (M := β) (fun _ => (abs_of_nonneg hβ).le)
    j hV ha hB hSupport (fun _ => ⟨hβ, le_rfl⟩)
  have hOperator := funext fun (r : ℝ) => funext fun (hr : 1 ≤ r) =>
    constant_guard c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn j (a := a) hB x hr hβ
  rw [← hOperator] at hGuard
  unfold trialRealTaylorWickSum newtonTaylorList
  exact hGuard.add hList

end QG.Scalar.Fields
