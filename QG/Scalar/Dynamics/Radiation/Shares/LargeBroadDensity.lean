import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! Square and interval centers in physical energy coordinates. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Canonical.RadialDelay (legEnergy)

open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private amp_density_integral amp_energy_density from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private softLabel_energy_ae from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

set_option autoImplicit false

private theorem broad_amplitude_of_smooth {y : Amp} (hy : SmoothEnergy y) : Amplitude y := by
  have hZero : xWeight 0 y = y := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, hZero] using hy 0

/-- The coherent square center is bounded by the product of the zeroth and
second physical amplitude norms. -/
theorem broad_square_center (c : Constants) {y : Amp} (hy : SmoothEnergy y) :
    responseCoherentSquareCenter (toAmp c y) ≤ normAmp y * xNorm 2 y / c.hbar := by
  have hWeight : weightAmp (fun k => bracket k ^ 2) y = xWeight 2 y := by
    funext k
    exact Complex.coe_smul _ _
  have hPair : (xNorm 1 y)^2 = (pairAmp y (xWeight 2 y)).re := by
    rw [← hWeight, window_weight_pair, xNorm, ← amp_density_integral (hy 1)]
    apply integral_congr_ae
    filter_upwards with k
    simp only [xWeight, weightedAmp, pow_one, ScalarModel.sq, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _), mul_pow, Finset.mul_sum]
  apply (softLabel_squareCenter c (hy 1)).trans
  apply div_le_div_of_nonneg_right _ c.quantum.le
  rw [hPair]
  exact (Complex.re_le_norm _).trans (pair_bound (broad_amplitude_of_smooth hy) (hy 2))

/-- The centered additive energy on a measurable interval equals the
physical amplitude mass on its inverse image, divided by the mass scale. -/
theorem broad_interval_center (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    {s : Set ℝ} (hs : MeasurableSet s) :
    let E := legEnergy c
    let f := toAmp c y
    (pairAmp f (weightAmp (fun k => s.indicator id (E k)) f)).re =
      normAmp ((E ⁻¹' s).indicator y)^2 / c.mass := by
  intro E f
  have hE : Measurable E := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
    fun_prop
  let A := E ⁻¹' s
  have hyA : Amplitude (A.indicator y) :=
    annulus_indicator_valid (hE hs) (broad_amplitude_of_smooth hy)
  rw [window_weight_pair, ← amp_density_integral hyA, ← integral_div]
  apply integral_congr_ae
  filter_upwards [softLabel_energy_ae c y] with k hk
  change s.indicator id (E k) * ScalarModel.sq f k = ScalarModel.sq (A.indicator y) k / c.mass
  by_cases hks : E k ∈ s
  · have hDensity : ScalarModel.sq y k = (c.hbar * ‖k‖) * ScalarModel.sq f k := by
      calc
        _ = ScalarModel.sq (toEnergy c (toAmp c y)) k := by simp only [ScalarModel.sq, hk]
        _ = _ := amp_energy_density c f k
    have hMasked : ScalarModel.sq (A.indicator y) k = ScalarModel.sq y k := by
      simp only [ScalarModel.sq, indicator_of_mem (show k ∈ A from hks)]
    rw [indicator_of_mem hks, hMasked, hDensity]
    change (c.hbar * ‖k‖ / c.mass) * ScalarModel.sq f k = _
    ring
  · simp [ScalarModel.sq, hks, show k ∉ A from hks]

end QG.Scalar.Dynamics.Radiation
