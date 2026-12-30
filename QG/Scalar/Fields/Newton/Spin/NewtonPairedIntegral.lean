import QG.Scalar.Fields.Newton.Spin.NewtonPositionSlots
import QG.Scalar.Fields.Newton.Activation.NewtonGramPair
import QG.Scalar.Fields.Newton.Spin.NewtonWeightedSlot

/-! Position symbols for the paired Taylor and weighted Gram operators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.BH.RegularFlow
open private trialPairedTaylorDensity_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

set_option autoImplicit false
set_option maxRecDepth 4096

variable (c : Constants) {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

local notation "hc" => hθc.measurable
local notation "hS" => HasCompactSupport.of_support_subset_isCompact hD hSupp

variable {f : Amp} (hf : Amplitude f) (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d))
    (hX : ∀ b, X 2 (trialLocalizedWave g θ θ' b (toEnergy c f)))

local notation "ρ" => newtonPositionIntensity θ (toEnergy c f)
local notation "V" => newtonCenteredColumn g θ θ' (toEnergy c f)
local notation "μ" => fun b => ((ρ b * trialFreeColumnEnergy (V b) : ℝ) : ℂ)

set_option maxHeartbeats 1000000 in
include hfc hfs hX in
/-- The reversed term adds the conjugate of the original value at the
same centre. Each shape is integrated against the real two-pair density. -/
theorem newton_paired_integral {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    (hA : ∀ i, TrialSlotEigen A i (ε i)) :
    let Y := fun b => μ b * (A + trialConjugateForm A) (fun _ => V b)
    Integrable Y ∧ newtonTaylorPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn ε A ⟨f,hf⟩ = ∫ b, Y b := by
  intro Y
  let W := newtonNonlinearPosition hg hc hθ'm hθ hθ' hS ε A c f
  obtain ⟨hI,hEq⟩ := newton_nonlinear_integral hg hc hθ'm hθ hθ' hS ε A hgi hθc hD hSupp
    hR hIn hA c
    (trialPairedTaylorDensity_bound (c := c) hg hc hθ'm hθ hθ' hS hgi hθc hD hSupp hR hIn ε A).choose_spec.2
    hf hfc hfs
  change Integrable W at hI
  have hC : Integrable (fun b => conj (W b)) :=
    hI.mono (Complex.continuous_conj.comp_aestronglyMeasurable hI.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by rw [Complex.norm_conj])
  have he : Y = fun b => W b + conj (W b) := by
    funext b
    have h := newton_position_slots hg hc hθ'm hθ hθ' hS hgi hθc c ε A hfc hfs b (hX b)
    dsimp only [Y,W]
    rw [h, add_apply, trialConjugateForm_apply, mul_add, map_mul, Complex.conj_ofReal]
  rw [he]
  refine ⟨hI.add hC,?_⟩
  rw [integral_add hI hC,integral_conj]
  exact congrArg (fun z : ℂ => z + conj z) hEq

include hfc hfs hX in
/-- The weighted insertion uses the actual frequency weight in the
Lebesgue energy norm of the recentered screened field. -/
theorem newton_gram_integral {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) :
    let Y := fun b => μ b * ((∑ i : Component, ∫ k, w k * ‖V b i k‖^2 : ℝ) : ℂ)
    Integrable Y ∧ newtonGramPair c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hw hwC ⟨f,hf⟩ = ∫ b, Y b := by
  have h := newton_paired_integral c hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hf hfc hfs hX _ _
    (trialWeightedEnergyTerm_pairedForm hw hwC).1
  simpa only [newtonGramPair, newton_weighted_value hw hwC] using h

end QG.Scalar.Fields
