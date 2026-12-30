import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomial

/-! The advanced pairing estimate for a finite Fourier polynomial on one harmonic. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The single-harmonic energy estimate bounds the imaginary pairing by the
finite coefficient energy times the angular factor `B / d`. -/
theorem stationWaveAdvancedPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a l B d : ℝ} (ha : a < l) (hB : 0 < B) (hd : 0 < d)
    (S : Finset ℤ) (x : ℤ → E) (Z : ℝ → E) (hZ : ContinuousOn Z (Icc a l))
    (hEnergy : d^2 * (∫ s in a..l, ‖Z s‖^2) ≤
      B^2 * ∫ s in a..l, ‖stationWavePolynomial (l-a) S x s‖^2) :
    |∫ s in a..l, (⟪Z s,stationWavePolynomial (l-a) S x s⟫_ℂ).im| ≤
      B * ∑ n ∈ S, ‖x n‖^2 / d := by
  let P := stationWavePolynomial (l-a) S x
  let p (s : ℝ) := (⟪Z s,P s⟫_ℂ).im
  have hP : Continuous P := by
    unfold P stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum S fun n _ =>
      ((map_continuous (fourier n)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
  have hAbs : IntervalIntegrable (fun s => |p s|) volume a l := by
    have hp : ContinuousOn p (Icc a l) :=
      Complex.continuous_im.comp_continuousOn (hZ.inner hP.continuousOn)
    exact hp.abs.intervalIntegrable_of_Icc ha.le
  have hZi : IntervalIntegrable (fun s => ‖Z s‖^2) volume a l :=
    (hZ.norm.pow 2).intervalIntegrable_of_Icc ha.le
  have hPi : IntervalIntegrable (fun s => ‖P s‖^2) volume a l :=
    (hP.norm.pow 2).intervalIntegrable a l
  have hScale : 0 < 2 * B * d := by positivity
  have hPoint (s : ℝ) : 2 * B * d * |p s| ≤ d^2 * ‖Z s‖^2 + B^2 * ‖P s‖^2 := by
    have hInner : |p s| ≤ ‖Z s‖ * ‖P s‖ :=
      (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have hScaled := mul_le_mul_of_nonneg_left hInner hScale.le
    nlinarith only [hScaled, sq_nonneg (d * ‖Z s‖ - B * ‖P s‖)]
  have hInt := intervalIntegral.integral_mono_on ha.le (hAbs.const_mul (2 * B * d))
    ((hZi.const_mul (d^2)).add (hPi.const_mul (B^2))) (fun s _ => hPoint s)
  rw [intervalIntegral.integral_add (hZi.const_mul (d^2)) (hPi.const_mul (B^2))] at hInt
  simp only [intervalIntegral.integral_const_mul] at hInt
  rw [← Finset.sum_div, ← stationWavePolynomial_norm ha S x, ← mul_div_assoc]
  change |∫ s in a..l, p s| ≤ B * (∫ s in a..l, ‖P s‖^2) / d
  apply (mul_le_mul_iff_right₀ hScale).mp
  calc
    _ ≤ 2 * B * d * (∫ s in a..l, |p s|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ha.le) hScale.le
    _ ≤ d^2 * (∫ s in a..l, ‖Z s‖^2) + B^2 * (∫ s in a..l, ‖P s‖^2) := hInt
    _ ≤ 2 * B^2 * (∫ s in a..l, ‖P s‖^2) := by
      change d^2 * (∫ s in a..l, ‖Z s‖^2) ≤ B^2 * (∫ s in a..l, ‖P s‖^2) at hEnergy
      nlinarith only [hEnergy]
    _ = _ := by field_simp [hd.ne']

end QG.Scalar.Measurements.Stations
