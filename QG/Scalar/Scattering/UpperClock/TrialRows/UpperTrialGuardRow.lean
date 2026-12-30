import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialGuardMeasurable
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow

/-! The physical Cartesian row of the positive localized guard. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

variable (c : Constants) (β : ℝ) {g θ θ' : Space3 → ℝ} {D : Set Space3} {R : ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)

def trialGuardUniformCost (c : Constants) (β : ℝ) (g : Space3 → ℝ) (D : Set Space3) (R : ℝ) :
    ℝ :=
  |β| * (Fintype.card Component * (volume : Measure Space3).real D *
       (6 * trialFourierScale^2 * (∫ y, ‖g y‖))^2)^2 * (c.hbar * R)^3

include hIn in
private theorem trialGuardSupport (d e : Spins 3) {z : Shell 3 × Shell 3}
    (hz : trialLocalizedGuardCoeff c β g θ θ' z.1 z.2 d e ≠ 0) :
    (∀ i, ‖z.1 i‖ ≤ R) ∧ ∀ i, ‖z.2 i‖ ≤ R := by
  obtain ⟨h₁,h₂⟩ := trialLocalizedGuardCoeff_support c β g θ θ' z.1 z.2 d e hz
  exact ⟨fun i => hIn _ (h₁ i), fun i => hIn _ (h₂ i)⟩

variable {S : Type*} [MeasurableSpace S] (τ : Measure S) [SFinite τ]
    {E : S → ℝ} (hE : Measurable E)

/-- Each spin component of the three-in, three-out guard row acts
on the original Cartesian occupations and preserves the spectators. -/
def trialLocalizedGuardRow (d e : Spins 3) (t : ℝ) :
    Lp ℂ 2 (τ.prod (volume : Measure (Shell 3))) →L[ℂ]
      Lp ℂ 2 (τ.prod (volume : Measure (Shell 3))) :=
  spatialTrialSpectatorRow c τ (m := 2) (n := 1) hE hR
    (trialLocalizedGuardCoeff_measurable c β hg hθm hθ'm d e)
    (C := trialGuardUniformCost c β g D R)
    (fun z => trialLocalizedGuardCoeff_norm_le c β hD hSupp hθ hθ' hR hIn z.1 z.2 d e)
    (fun hz => trialGuardSupport c β hIn d e hz) t

theorem trialLocalizedGuardRow_norm_le (d e : Spins 3) (t : ℝ) :
    ‖trialLocalizedGuardRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ hE d e t‖ ≤
      Real.sqrt (spatialTrialRowPrice 2 1 R (trialGuardUniformCost c β g D R)) :=
  spatialTrialSpectatorRow_norm_le c τ hE hR _ _ _ t

/-- Both signed free limits on the actual Cartesian guard block,
uniform in the choice of the spectator measure for the norm bound. -/
theorem trialLocalizedGuardRow_tendsto (ϑ : Cutoff) (d e : Spins 3)
    (u : Lp ℂ 2 (τ.prod (volume : Measure (Shell 3)))) :
    Tendsto (fun t => trialLocalizedGuardRow c β hg hθm hθ'm hD hSupp hθ hθ' hR hIn τ hE d e t u)
      (cocompact ℝ) (𝓝 0) :=
  spatialTrialSpectatorRow_tendsto c τ hE hR _ _ _ ϑ u

end QG.Scalar.Scattering
