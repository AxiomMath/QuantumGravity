import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearSupport
import QG.Scalar.Fields.Newton.Angular.HighConeChartFlux

/-! The cone test in inverse-sheared stationary coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialStrongChart_norm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearSupport
open private frameCoordinates from QG.Scalar.Geometry.Dirichlet.PhaseRiesz

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The free term in the cut coordinates adds back to the stationary energy
at the literal inverse-sheared amplitude. -/
theorem high_cone_chart_energy (c : Constants) {y : Amp} (hy : X 2 y) :
    normAmp y ^ 2 + trialEinsteinPhysicalRemainder c (trialStrongPoint hy) =
      (einsteinStationary c).E (trialEinsteinInverse c y) := by
  have hA := (amplitude_norm_of_X hy).1
  have hFree : strongFree (trialStrongPoint hy) = normAmp y ^ 2 := by
    change trialFreeColumnEnergy (trialDeweightCoordinates (coordinates 2 y)) = _
    rw [trialDeweightCoordinates_physical hy, trialFreeColumnEnergy_physical hA, pair_norm_sq hA,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  change normAmp y ^ 2 +
    ((einsteinStationary c).e (coordinates 2 y - trialEinsteinStrongShear c (coordinates 2 y)
      (coordinates 2 y)) - strongFree (trialStrongPoint hy)) = _
  rw [hFree, StationaryEnergy.E, (trialEinsteinInverse_coordinates c hy).2]
  ring

/-- The inverse shear maps a sufficiently small closed strong ball into
any prescribed open strong ball, uniformly over the Fourier support. -/
theorem high_cone_chart_inverse_ball (c : Constants) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ {y : Amp}, X 2 y → xNorm 2 y ≤ r → inBall ρ (trialEinsteinInverse c y) := by
  let Q (z : Phase) := z - trialEinsteinStrongShear c z z
  have hQ : Continuous Q := continuous_id.sub
    ((trialEinsteinStrongShear c).continuous.clm_apply continuous_id)
  have h0 : Q 0 = 0 := by simp [Q]
  have hC : Continuous (fun z : Phase => ‖frameCoordinates‖ * ‖Q z‖) :=
    continuous_const.mul hQ.norm
  have hNear : ∀ᶠ z : Phase in 𝓝 0, ‖frameCoordinates‖ * ‖Q z‖ < ρ := by
    apply hC.continuousAt.eventually_lt continuousAt_const
    simpa only [h0, norm_zero, mul_zero] using hρ
  obtain ⟨d, hd, hSmall⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨d / 2, half_pos hd, fun {y} hy hSize => ?_⟩
  obtain ⟨hX, he⟩ := trialEinsteinInverse_coordinates c hy
  have hIn : dist (coordinates 2 y) 0 < d := by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy).trans_lt (hSize.trans_lt (half_lt_self hd))
  refine ⟨hX, (trialStrongChart_norm hX).trans_lt ?_⟩
  rw [he]
  exact hSmall hIn

/-- The stationary cone on a common strong ball supplies the sheared
cone on bounded Fourier supports. -/
theorem high_cone_chart_of_stationary (c : Constants)
    (hCone : ∃ ρ > 0, ∀ {R : ℝ} {z : Amp}, 0 ≤ R → inBall ρ z →
      (∀ᵐ k ∂volume, R < ‖k‖ → z k = 0) → ‖flux z‖ ≤ (einsteinStationary c).E z) :
    ∃ r > 0, ∀ {R : ℝ} {y : Amp}, 0 ≤ R → ∀ hy : X 2 y,
      (∀ᵐ k ∂volume, R < ‖k‖ → y k = 0) → xNorm 2 y ≤ r →
      ‖flux y‖ ≤ normAmp y ^ 2 + trialEinsteinPhysicalRemainder c (trialStrongPoint hy) := by
  obtain ⟨ρ, hρ, hc⟩ := hCone
  obtain ⟨r, hr, hb⟩ := high_cone_chart_inverse_ball c hρ
  refine ⟨r, hr, fun {R y} hR hy hs hSize => ?_⟩
  rw [high_cone_chart_energy c hy, ← high_cone_chart_inverse_flux c hy]
  exact hc (add_nonneg hR hR) (hb hy hSize) (trialEinsteinInverse_support c hR hy hs)

end QG.Scalar.Fields
