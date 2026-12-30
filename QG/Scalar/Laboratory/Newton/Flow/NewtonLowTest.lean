import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Free pairing and dilated phase norm for directions in a low-frequency ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm dilatedEnergy lower_X weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Move the inverse frequency on the energy onto the supported test direction. -/
theorem newton_inverse_low {u : ℝ} {y v : Amp} (hy : X 2 y)
    (hyW : Amplitude (weightAmp newtonInverseFrequency y)) (hu : 0 < u) (hv : X 2 v)
    (hs : ∀ k : Space3, u ≤ ‖k‖ → v k = 0) :
    |trialWeakPhasePair (newtonPoint y) (newtonPoint v)| ≤
      2 * normAmp (weightAmp newtonInverseFrequency y) * u * normAmp v := by
  let U := Metric.ball (0 : Space3) u
  let χ : Space3 → ℝ := U.indicator fun k => ‖k‖
  have hχ : Measurable χ := measurable_norm.indicator measurableSet_ball
  have hχBound (k : Space3) : |χ k| ≤ u * bracket k ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    dsimp only [χ]
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk, abs_of_nonneg (norm_nonneg k)]
      exact (mem_ball_zero_iff.mp hk).le
    · simpa only [indicator_of_notMem hk, abs_zero] using hu.le
  obtain ⟨hAmp, hNorm⟩ := weighted_amplitude_of_X (lower_X (Nat.zero_le _) hv).1 hχ hχBound
  have hPair : pairAmp y v = pairAmp (weightAmp newtonInverseFrequency y) (weightedAmp v χ) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    apply Finset.sum_congr rfl
    intro i _
    by_cases hInside : k ∈ U
    · simp only [weightAmp, weightedAmp, χ, indicator_of_mem hInside, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal, newtonInverseFrequency,
        Complex.ofReal_inv]
      have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
      symm
      calc
        _ = ((‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) * (conj (y k i) * v k i) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hK, one_mul]
    · have hvZero := hs k (le_of_not_gt (fun lt => hInside (mem_ball_zero_iff.mpr lt)))
      simp [weightedAmp, hvZero]
  rw [newton_point_eq hy, newton_point_eq hv, trialWeakPhasePair_physical hy hv,
    hPair, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hBound := (Complex.abs_re_le_norm _).trans (pair_bound hyW hAmp)
  have hNorm' : normAmp (weightedAmp v χ) ≤ u * normAmp v := by
    simpa only [xNorm, xWeight_zero_eq] using hNorm
  calc
    _ ≤ 2 * (normAmp (weightAmp newtonInverseFrequency y) * normAmp (weightedAmp v χ)) :=
      mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ ≤ 2 * (normAmp (weightAmp newtonInverseFrequency y) * (u * normAmp v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm' (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- Dilation takes the supported test to the unit ball, where the order-two
energy weight is bounded by two. -/
theorem newton_low_dilation {u : ℝ} {v : Amp} (hu : 0 < u) (hv : X 2 v)
    (hs : ∀ k : Space3, u ≤ ‖k‖ → v k = 0) :
    ‖newtonPhaseDilation hu (newtonPoint v)‖ ≤ 2 * Real.sqrt u * normAmp v := by
  let z := dilatedEnergy u v
  have hz : X 2 z := (dilatedEnergy_X_of_pos hu hv).1
  have hOff (k : Space3) (hk : 1 ≤ ‖k‖) : z k = 0 := by
    have hK : u ≤ ‖u • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu.le]
      exact le_mul_of_one_le_right hu.le hk
    funext i
    simp [z, dilatedEnergy, hs (u • k) hK]
  let U := Metric.ball (0 : Space3) 1
  let χ : Space3 → ℝ := U.indicator fun k => bracket k ^ 2
  have hχ : Measurable χ := by
    apply Measurable.indicator _ measurableSet_ball
    unfold bracket
    fun_prop
  have hχBound (k : Space3) : |χ k| ≤ 2 * bracket k ^ (0 : ℕ) := by
    rw [pow_zero, mul_one]
    dsimp only [χ]
    by_cases hk : k ∈ U
    · have hnorm : ‖k‖ < 1 := mem_ball_zero_iff.mp hk
      rw [indicator_of_mem hk, abs_of_nonneg (sq_nonneg _), bracket,
        Real.sq_sqrt (by positivity)]
      have hSq := pow_le_pow_left₀ (norm_nonneg k) hnorm.le 2
      linarith only [hSq]
    · simp only [indicator_of_notMem hk, abs_zero]
      norm_num
  have hWeight : xWeight 2 z = weightedAmp z χ := by
    funext k
    by_cases hk : k ∈ U
    · simp only [xWeight, weightedAmp, χ, indicator_of_mem hk]
    · have hZero := hOff k (le_of_not_gt (fun lt => hk (mem_ball_zero_iff.mpr lt)))
      simp [xWeight, weightedAmp, hZero]
  have hNorm := (weighted_amplitude_of_X (lower_X (Nat.zero_le _) hz).1 hχ hχBound).2
  have hStrong : xNorm 2 z ≤ 2 * normAmp z := by
    simpa only [xNorm, hWeight, xWeight_zero_eq] using hNorm
  have hPhysical : normAmp z = Real.sqrt u * normAmp v := by
    rw [← weakNorm_physical hz, ← newtonPhaseDilation_apply hu hv,
      newtonPhaseDilation_weakNorm hu, weakNorm_physical hv]
  rw [newton_point_eq hv, newtonPhaseDilation_apply hu hv]
  change ‖coordinates 2 z‖ ≤ _
  exact (coordinates_norm_le_xNorm hz).trans (hStrong.trans_eq (by rw [hPhysical, mul_assoc]))

end QG.Scalar.Laboratory
