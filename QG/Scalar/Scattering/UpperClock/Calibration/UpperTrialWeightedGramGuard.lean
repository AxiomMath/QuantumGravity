import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedGramTaylor

/-! The unweighted removal in the ordered subtraction is the
guard already used in the original Taylor Wick operator. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel
open private guardEntries_measurable guardEntries_bound guardEntries_support
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardAdjoint
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialTripleKernel from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorEnergy

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθc : Continuous θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g) {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) {r L : ℝ} (hr : 1 ≤ r) (hL : 0 ≤ L) (f : ℝ → ℝ)

variable (β : ℝ)

private theorem trialGuardFockSeries_eq_cartesian (t : ℝ) :
    trialGuardFockSeries x.F hV c β hg hθc.measurable hθ'm hD hSupp hθ hθ' hR hIn hr hL t =
      trialCartesianFockSeries x.F hV c hR
        (guardEntries_measurable c β hg hθc.measurable hθ'm)
        (guardEntries_bound c β hD hSupp hθ hθ' hR hIn)
        (guardEntries_support c β hIn) hr hL t := rfl

private theorem trialWindowedCartesianFockSeries_congr_kernel
    {K J : Spins 3 → Spins 3 → Shell 3 × Shell 3 → ℂ} {C B : ℝ}
    (hmK : ∀ d e, Measurable (K d e)) (hmJ : ∀ d e, Measurable (J d e))
    (hbK : ∀ d e z, ‖K d e z‖ ≤ C) (hbJ : ∀ d e z, ‖J d e z‖ ≤ B)
    (hsK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
    (hsJ : ∀ d e {z}, J d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R)
    (he : K = J) (t : ℝ) :
    trialWindowedCartesianFockSeries (m := 1) (n := 1) x hV hR hmK hbK hsK hr hL f t =
      trialWindowedCartesianFockSeries (m := 1) (n := 1) x hV hR hmJ hbJ hsJ hr hL f t := by
  subst J
  apply ContinuousLinearMap.ext
  intro v
  unfold trialWindowedCartesianFockSeries trialCartesianFockSeries
  congr 2

/-- With unit weight the original Taylor guard equals the exact
three-leg removal Gram on the same count-windowed Fock space. -/
theorem trialWeightedGramWindowed_one_eq_guard :
    trialWeightedGramWindowed x hV hg hθc hθ'm hθ hθ' hgi hD hSupp hR hIn hr hL f
        (w := fun _ => 1) measurable_const (W := 1) (fun _ => abs_one.le) =
      trialAnnularCountWindow x.F hV f r *
        trialGuardFockSeries x.F hV c 1 hg hθc.measurable hθ'm hD hSupp hθ hθ' hR hIn hr hL 0 *
        trialAnnularCountWindow x.F hV f r := by
  rw [trialGuardFockSeries_eq_cartesian x hV hg hθc hθ'm hθ hθ' hD hSupp hR hIn hr hL 1 0]
  unfold trialWeightedGramWindowed
  refine trialWindowedCartesianFockSeries_congr_kernel x hV hR hr hL f _ _ _ _ _ _ ?_ 0
  funext d e z
  exact trialLocalizedWeightedGuardCoeff_one c g θ θ' z.1 z.2 d e

end QG.Scalar.Scattering
