import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane
import QG.Scalar.Fields.Operators.MomentumFlights

/-! A uniform annular bound for the localized inner calibration pair. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false

private theorem pairTaper_sq_lower {j : ℕ} (t : Index j) {k : Space3} (hk : k ∈ annulus t) :
    min 1 (radius t)⁻¹ ≤ 2 * pairTaper t k ^ 2 := by
  have hs := radius_pos t
  have hBand : radius t ≤ ‖k‖ ∧ ‖k‖ < 2 * radius t := hk
  have hkPos := hs.trans_le hBand.1
  have hTaper : min 1 (Real.sqrt ‖k‖)⁻¹ = Real.sqrt (min 1 ‖k‖⁻¹) := by
    rw [Monotone.map_min Real.sqrt_monotone, Real.sqrt_one, Real.sqrt_inv]
  rw [pairTaper, indicator_of_mem hk, hTaper, Real.sq_sqrt (le_min zero_le_one (inv_nonneg.mpr hkPos.le)),
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine min_le_min (by norm_num) ?_
  calc
    (radius t)⁻¹ = 2 * (2 * radius t)⁻¹ := by field_simp [hs.ne']
    _ ≤ 2 * ‖k‖⁻¹ := mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (by positivity) hkPos).mpr hBand.2.le) (by norm_num)

/-- On one dyadic annulus, localizing with the pair taper costs at most
a factor two in squared amplitude norm relative to the tapered input. -/
theorem orbit_calibration_pair_bound_at {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (b : Space3) {z : Amp} (hz : Amplitude z) :
    normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) b z) ^ 2 ≤
      2 * normAmp (weightAmp (pairTaper t) z) ^ 2 := by
  let s := radius t
  let χ := responseCalibrationChi s
  let masked := (annulus t).indicator z
  let wave := trialLocalizedWave (patch ℓ) χ χ b masked
  have hMasked : Amplitude masked := amplitude_indicator hz (annulus_measurable t)
  have hInput : trialLocalizedWave (patch ℓ) χ χ b z = wave := by
    funext p a
    simp only [wave, trialLocalizedWave]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun k => ?_
    have hχ : χ = (annulus t).indicator (fun _ => 1) := rfl
    rw [hχ]
    by_cases hk : k ∈ annulus t <;> simp [masked, hk]
  have hPatch (y : Space3) : |patch ℓ y| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range (ℓ⁻¹ • y)).1).trans_le
      (trialPositionBump_range (ℓ⁻¹ • y)).2
  have hWave : Amplitude wave ∧ normAmp wave ≤ normAmp masked :=
    responseCalibration_localize_bound (patch_measurable ℓ) hPatch (patch_integrable hℓ) b s hMasked
  have hTaperNorm : normAmp (weightedAmp wave (pairTaper t)) ≤
      Real.sqrt (min 1 s⁻¹) * normAmp masked :=
    ((calibration_weight_bound hWave.1 (pairTaper_measurable t) (Real.sqrt_nonneg _) (fun k => by
      rw [pairTaper_eq t]
      exact responseCalibrationPairTaper_le (radius_pos t) k)).2).trans
      (mul_le_mul_of_nonneg_left hWave.2 (Real.sqrt_nonneg _))
  have hOut := pow_le_pow_left₀ (show 0 ≤ normAmp (weightedAmp wave (pairTaper t)) from
    Real.sqrt_nonneg _) hTaperNorm 2
  rw [mul_pow, Real.sq_sqrt (le_min zero_le_one (inv_nonneg.mpr (radius_pos t).le))] at hOut
  have hWeighted : Amplitude (weightedAmp z (pairTaper t)) :=
    (calibration_weight_bound hz (pairTaper_measurable t) zero_le_one (fun k =>
      (abs_of_nonneg (pairTaper_bounds t k).1).trans_le (pairTaper_bounds t k).2)).1
  have hIn : min 1 s⁻¹ * normAmp masked ^ 2 ≤ 2 * normAmp (weightedAmp z (pairTaper t)) ^ 2 := by
    rw [calibration_normAmp_sq hMasked, calibration_normAmp_sq hWeighted, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (((hMasked.1 a).integrable_norm_pow (by decide)).const_mul _)
      (((hWeighted.1 a).integrable_norm_pow (by decide)).const_mul _) (fun k => ?_)
    change min 1 s⁻¹ * ‖masked k a‖ ^ 2 ≤ 2 * ‖pairTaper t k • z k a‖ ^ 2
    by_cases hk : k ∈ annulus t
    · rw [show masked k a = z k a from congrFun (indicator_of_mem hk z) a,
        norm_smul, Real.norm_of_nonneg (pairTaper_bounds t k).1, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pairTaper_sq_lower t hk) (sq_nonneg _)
    · simp [masked, pairTaper, hk]
  have hWeightEq : weightedAmp z (pairTaper t) = weightAmp (pairTaper t) z := by
    funext k a
    simp only [weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [pairTaper_eq t, responseCalibration_localize_pair_eq, hInput, ← pairTaper_eq t, ← hWeightEq]
  exact hOut.trans hIn

/-- Summing the individual dyadic bounds gives the localized inner-pair estimate. -/
theorem orbit_calibration_pair_bound (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (b : Space3) {z : Amp} (hz : Amplitude z) :
    (∑ t : Index j,
      normAmp (trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t)) (pairTaper t) b z) ^ 2) ≤
      2 * ∑ t : Index j, normAmp (weightAmp (pairTaper t) z) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => orbit_calibration_pair_bound_at t hℓ b hz

end QG.Scalar.Dynamics.Einstein
