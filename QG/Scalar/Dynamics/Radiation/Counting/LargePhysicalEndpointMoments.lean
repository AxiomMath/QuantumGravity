import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLabels
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalMomentConvergence

/-! A common fitted endpoint for weighted charge and moment comparisons. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields

/-- The energy and flux centre is common to the macroscopic limit and the
two fluctuation comparisons on the reached column. -/
theorem fittedEndpoint_centre_and_moment_convergence {c : Constants} {x : Realized c}
    (S : Sectors x.H) (v : ℕ → x.H.E)
    {r : Amp} {L b : ℕ → ℝ} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop atTop)
    (hb₀ : Tendsto b atTop (𝓝 0)) (y : ℕ → Amp) (F : ℝ → Amp → ℝ)
    (hu : ∀ n, Amplitude ((b n ^ 2)⁻¹ • y n))
    (hY : Tendsto (fun n => normAmp ((b n ^ 2)⁻¹ • y n - toEnergy c r)) atTop (𝓝 0))
    {A : ℝ} (hFit : ∀ᶠ n in atTop, |F (L n) (y n) - (normAmp (y n)) ^ 2| ≤ A * |b n| ^ 6)
    (α β : ℕ → ℂ) (hα : ∀ n, ‖α n‖ = 1) (hβ : ∀ n, ‖β n‖ = 1) :
    let C (n : ℕ) : Four := L n • (F (L n) (y n), flux (y n))
    FittedClockWickComparison r b C (fun n => α n • v n)
      (atTop ⊓ 𝓟 {n | |b n| ≤ (L n)^(-(1/8 : ℝ))}) →
    FittedClockWickComparison r b C (fun n => β n • v n)
      (atTop ⊓ 𝓟 {n | |b n| ≤ (L n)^(-(1/8 : ℝ))}ᶜ) →
    Tendsto (fun n => (L n * b n ^ 4)⁻¹ • C n) atTop (𝓝 (meanCharge c r)) ∧
    ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (x.C.charge.law (v n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν := by
  intro C hSmall hLarge
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := by
    filter_upwards [hs.eventually (eventually_ge_atTop 1)] with n hn
    intro h
    simp [countScale, h] at hn
    exact zero_lt_one.not_ge hn
  refine ⟨fittedEndpoint_centre_tendsto y F he (hL.eventually (eventually_gt_atTop 0)) hb hb₀ hu hY hFit,?_⟩
  exact chargeMomentConvergence_of_clock_wick_words S v hr he C α β hα hβ hSmall hLarge

end QG.Scalar.Dynamics.Radiation
