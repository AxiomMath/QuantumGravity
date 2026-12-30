import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramCap

/-! The original stage bias guard is the constant-weight instance
of the capped removal Gram. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy
open private guardEntries guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint

private theorem trialLocalizedGram_const (g θ θ' : Space3 → ℝ) (β : ℝ)
    (k l : Space3) (d e : Component) :
    trialLocalizedWeightedGram g θ θ' (fun _ => β) k l d e =
      (β : ℂ) * trialLocalizedGram g θ θ' k l d e := by
  unfold trialLocalizedWeightedGram trialLocalizedGram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by ring

private theorem trialTripleKernel_const (c : Constants) (g θ θ' : Space3 → ℝ) (β : ℝ) :
    trialTripleKernel c g θ θ' (fun _ => β) = guardEntries (g := g) (θ := θ) (θ' := θ') c β := by
  funext d e z
  change trialLocalizedWeightedGuardCoeff c g θ θ' (fun _ => β) z.1 z.2 d e =
    trialLocalizedGuardCoeff c β g θ θ' z.1 z.2 d e
  simp only [trialLocalizedWeightedGuardCoeff, trialLocalizedGuardCoeff, trialLocalizedGram_const]
  ring

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
    (hθm : Measurable θ) (hθ'm : Measurable θ')
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hgi : Integrable g)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    {β : ℝ} (hβ : 0 ≤ β) {a r L : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : ∀ y, |f y| ≤ 1) (hSupport : ∀ y, L < y → f y = 0)

local notation "W" => trialAnnularCountWindow x.F hV f r
local notation "P" => x.F.energy.P (Iic (c.mass * (4*a*r)))
local notation "G" => trialGuardFockSeries x.F hV c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn hr hL 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
include hG hgi hβ ha hf hSupport in
/-- Both physical cuts bound the actual bias guard by the exact coefficient
times the cubed energy cap, with spectator count unrestricted. -/
theorem trialPhysicalGuard_norm_le :
    ‖P * carry (x.F.scaling r) (W*G*W) * P‖ ≤ β * (4*c.mass*a)^3 := by
  let C := trialGuardUniformCost c β g D R
  have h (K : Spins 3 → Spins 3 → Shell 3 × Shell 3 → ℂ)
      (he : trialTripleKernel c g θ θ' (fun _ => β) = K)
      (hm : ∀ d e, Measurable (K d e))
      (hC : ∀ d e z, ‖K d e z‖ ≤ C)
      (hs : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R) :
      ‖P * carry (x.F.scaling r)
        (trialWindowedCartesianFockSeries x hV hR hm hC hs hr hL f 0) * P‖ ≤
        β * (4*c.mass*a)^3 := by
    subst K
    exact trialPhysicalWeightedGram_norm_le x hV hg hG hθm hθ'm measurable_const hθ hθ' hgi
      hD hSupp hR hIn (fun _ => ⟨hβ, le_rfl⟩) hm hC hs ha hr hL f hf hSupport
  exact h _ (trialTripleKernel_const c g θ θ' β)
    (guardEntries_measurable c β hg hθm hθ'm)
    (guardEntries_bound c β hD hSupp hθ hθ' hR hIn) (guardEntries_support c β hIn)

end QG.Scalar.Scattering
