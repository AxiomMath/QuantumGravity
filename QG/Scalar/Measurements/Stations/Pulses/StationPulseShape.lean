import QG.Scalar.Measurements.Stations.Pulses.StationPulseArea
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The three smooth phase steps in Volume III. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel
open private stationPhaseArea continuous_stationPrimitive from QG.Scalar.Measurements.Stations.Pulses.StationPulseArea

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def stationStepRadius : ℝ := 1 / 1024

private def stationStepBump : ContDiffBump (0 : ℝ) :=
  ⟨stationStepRadius / 2, stationStepRadius, by norm_num [stationStepRadius], by norm_num [stationStepRadius]⟩

private def stationStepRate : ℝ → ℝ := stationStepBump.normed volume

private theorem stationStepRate_smooth (n : ℕ∞) : ContDiff ℝ n stationStepRate :=
  stationStepBump.contDiff_normed

private theorem stationStepRate_support : tsupport stationStepRate ⊆ Icc (-stationStepRadius) stationStepRadius := by
  rw [stationStepRate, stationStepBump.tsupport_normed_eq]
  intro t ht
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
  exact abs_le.mp ht

private theorem stationStepRate_zero {t : ℝ} (ht : t ∉ Icc (-stationStepRadius) stationStepRadius) :
    stationStepRate t = 0 := image_eq_zero_of_notMem_tsupport fun he => ht (stationStepRate_support he)

private def stationStep (t : ℝ) := ∫ u in (-1 : ℝ)..t, stationStepRate u

private theorem stationStep_deriv (t : ℝ) : HasDerivAt stationStep (stationStepRate t) t :=
  intervalIntegral.integral_hasDerivAt_right ((stationStepRate_smooth 0).continuous.intervalIntegrable _ _)
    ((stationStepRate_smooth 0).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    (stationStepRate_smooth 0).continuous.continuousAt

private theorem stationStep_zero {t : ℝ} (ht : t ≤ -stationStepRadius) : stationStep t = 0 := by
  unfold stationStep
  rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := t)]
  apply intervalIntegral.integral_congr
  intro u hu
  by_contra hn
  have hi : u ∈ Function.support (stationStepBump.normed volume) := hn
  rw [stationStepBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hi
  have hε : (-1 : ℝ) ≤ -stationStepRadius := by norm_num [stationStepRadius]
  exact (not_lt_of_ge (hu.2.trans (max_le hε ht))) hi.1

private theorem stationStep_one {t : ℝ} (ht : stationStepRadius ≤ t) : stationStep t = 1 := by
  unfold stationStep
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact stationStepBump.integral_normed
  · intro u hu
    have he := stationStepRate_support (subset_closure hu)
    exact ⟨by have := he.1; norm_num [stationStepRadius] at this ⊢; linarith, he.2.trans ht⟩

private def stationThreePhase (z t : ℝ) : ℝ :=
  z * stationStep (t - 2 * stationStepRadius) +
    (3 * Real.pi - 2 * z) * stationStep (t - 1 / 2) +
    z * stationStep (t - (1 - 2 * stationStepRadius))

private def stationThreeRate (z t : ℝ) : ℝ :=
  (z * stationStepRate (t - 2 * stationStepRadius) +
    (3 * Real.pi - 2 * z) * stationStepRate (t - 1 / 2) +
    z * stationStepRate (t - (1 - 2 * stationStepRadius))) / 2

private theorem stationThreeRate_smooth (z : ℝ) (n : ℕ∞) : ContDiff ℝ n (stationThreeRate z) := by
  unfold stationThreeRate
  have hs (s : ℝ) : ContDiff ℝ n (fun t : ℝ => stationStepRate (t - s)) :=
    (stationStepRate_smooth n).comp (by fun_prop)
  exact (((contDiff_const.mul (hs _)).add (contDiff_const.mul (hs _))).add
    (contDiff_const.mul (hs _))).div_const _

private theorem stationThreeRate_nonneg {z : ℝ} (hz : z ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4))
    (t : ℝ) : 0 ≤ stationThreeRate z t := by
  have h₁ : 0 ≤ z := by linarith [Real.pi_pos, hz.1]
  have h₂ : 0 ≤ 3 * Real.pi - 2 * z := by linarith [Real.pi_pos, hz.2]
  have h3 (s : ℝ) : 0 ≤ stationStepRate s := stationStepBump.nonneg_normed s
  exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg h₁ (h3 _)) (mul_nonneg h₂ (h3 _)))
    (mul_nonneg h₁ (h3 _))) (by norm_num)

private theorem stationThreeRate_symmetric (z t : ℝ) : stationThreeRate z (1 - t) = stationThreeRate z t := by
  have he (u : ℝ) : stationStepRate (-u) = stationStepRate u := stationStepBump.normed_neg u
  unfold stationThreeRate
  rw [show 1 - t - 2 * stationStepRadius = -(t - (1 - 2 * stationStepRadius)) by ring,
    show 1 - t - 1 / 2 = -(t - 1 / 2) by ring,
    show 1 - t - (1 - 2 * stationStepRadius) = -(t - 2 * stationStepRadius) by ring,
    he, he, he]
  ring

private theorem stationThreeRate_support (z : ℝ) : tsupport (stationThreeRate z) ⊆
    Icc stationStepRadius (1 - stationStepRadius) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have hOutside := not_and_or.mp (show ¬ (stationStepRadius ≤ t ∧ t ≤ 1 - stationStepRadius) from hn)
  rcases hOutside with hLo | hHi
  all_goals
    have h₁ : stationStepRate (t - 2 * stationStepRadius) = 0 := stationStepRate_zero (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    have h₂ : stationStepRate (t - 1 / 2) = 0 := stationStepRate_zero (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    have h₃ : stationStepRate (t - (1 - 2 * stationStepRadius)) = 0 := stationStepRate_zero (fun hm => by
      have := hm.1; have := hm.2; norm_num [stationStepRadius] at *; linarith)
    exact ht (by rw [stationThreeRate, h₁, h₂, h₃]; ring)

private theorem stationThreePhase_deriv (z t : ℝ) :
    HasDerivAt (stationThreePhase z) (2 * stationThreeRate z t) t := by
  have hs (a : ℝ) := (stationStep_deriv (t - a)).comp t ((hasDerivAt_id t).sub_const a)
  have h := (((hs (2 * stationStepRadius)).const_mul z).add
    ((hs (1 / 2)).const_mul (3 * Real.pi - 2 * z))).add ((hs (1 - 2 * stationStepRadius)).const_mul z)
  convert h using 1
  · rfl
  · unfold stationThreeRate
    ring

private theorem stationThreePhase_zero (z : ℝ) : stationThreePhase z 0 = 0 := by
  unfold stationThreePhase
  rw [stationStep_zero (by norm_num [stationStepRadius] : 0 - 2 * stationStepRadius ≤ -stationStepRadius),
    stationStep_zero (by norm_num [stationStepRadius] : (0 : ℝ) - 1 / 2 ≤ -stationStepRadius),
    stationStep_zero (by norm_num [stationStepRadius] : 0 - (1 - 2 * stationStepRadius) ≤ -stationStepRadius)]
  ring

private theorem stationThreePhase_one (z : ℝ) : stationThreePhase z 1 = 3 * Real.pi := by
  unfold stationThreePhase
  rw [stationStep_one (by norm_num [stationStepRadius] : stationStepRadius ≤ 1 - 2 * stationStepRadius),
    stationStep_one (by norm_num [stationStepRadius] : stationStepRadius ≤ (1 : ℝ) - 1 / 2),
    stationStep_one (by norm_num [stationStepRadius] : stationStepRadius ≤ 1 - (1 - 2 * stationStepRadius))]
  ring

private theorem stationThreePhase_integral (z t : ℝ) :
    stationThreePhase z t = 2 * ∫ u in (0 : ℝ)..t, stationThreeRate z u := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => stationThreePhase_deriv z u)
      ((continuous_const.mul (stationThreeRate_smooth z 0).continuous).intervalIntegrable _ _),
    stationThreePhase_zero, sub_zero]

end QG.Scalar.Measurements.Stations
