import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocity

/-! The physical velocity pairs with the test before its radial weight. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

/-- The radial test of a real screen functional is twice the imaginary
part of the unweighted pairing against its velocity. -/
theorem orbit_velocity_test (F : screenSpace →L[ℝ] ℝ) {z : Amp}
    (hz : Amplitude (weightAmp (fun k => ‖k‖) z)) :
    F (orbitPoint hz) = 2 * (pairAmp (orbitVelocity F) z).im := by
  rw [orbit_riesz_apply F hz, orbitVelocity, pair_smul_left]
  change (pairAmp (orbitRiesz F) (weightedAmp z (fun k => ‖k‖))).re =
    2 * (conj (-Complex.I / 2) * pairAmp (weightedAmp (orbitRiesz F) (fun k => ‖k‖)) z).im
  have hTwo : conj (2 : ℂ) = 2 := by
    simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal (2 : ℝ)
  rw [weighted_amp_pair, map_div₀, map_neg, Complex.conj_I, neg_neg, hTwo,
    div_mul_eq_mul_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.div_ofReal_im, Complex.I_mul_im]
  ring

end QG.Scalar.Dynamics.Einstein
