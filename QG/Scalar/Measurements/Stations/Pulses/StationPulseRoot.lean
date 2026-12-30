import QG.Scalar.Measurements.Stations.Pulses.StationPulseShape
import Mathlib.Topology.Order.IntermediateValue

/-! The intermediate value argument for the signed area of the three-step phase. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel
open private stationPhaseArea stationPhaseArea_add stationPhaseArea_congr stationPhaseArea_const
  stationPhaseArea_abs_le stationPhaseIntegral_norm from QG.Scalar.Measurements.Stations.Pulses.StationPulseArea
open private stationStep stationStepRadius stationStep_zero stationStep_one stationStep_deriv stationThreePhase
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseShape

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem stationCis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis, cis, cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem stationCis_conj (a : ℝ) : conj (cis a) = cis (-a) := by
  rw [cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

private theorem stationCis_im (a : ℝ) : (cis a).im = Real.sin a := by
  rw [cis, Complex.exp_im]
  simp [Complex.mul_re, Complex.mul_im]

private def stationThreePhaseExponential (z t : ℝ) := cis (stationThreePhase z t)

private theorem stationThreePhaseExponential_continuous :
    Continuous (Function.uncurry stationThreePhaseExponential) := by
  have hStep : Continuous stationStep := continuous_iff_continuousAt.mpr fun t =>
    (stationStep_deriv t).continuousAt
  change Continuous (fun v : ℝ × ℝ => Complex.exp (Complex.I * (stationThreePhase v.1 v.2 : ℝ)))
  unfold stationThreePhase
  fun_prop

private theorem stationThreePhaseExponential_norm (z t : ℝ) : ‖stationThreePhaseExponential z t‖ ≤ 1 :=
  (Complex.norm_exp_I_mul_ofReal _).le

private theorem stationPhaseArea_continuous_param {f : ℝ → ℝ → ℂ}
    (hc : Continuous f.uncurry) : Continuous (fun z => stationPhaseArea (f z) 0 1) := by
  have hInner (z t : ℝ) : (∫ u in (0 : ℝ)..t, f z u) = t • ∫ u in (0 : ℝ)..1, f z (u * t) := by
    simpa only [zero_mul, one_mul] using (intervalIntegral.smul_integral_comp_mul_right (f z) t
      (a := (0 : ℝ)) (b := 1)).symm
  have hInt : Continuous (fun v : ℝ × ℝ => ∫ u in Icc (0 : ℝ) 1, f v.1 (u * v.2)) := by
    apply continuous_parametric_integral_of_continuous (μ := volume) _ isCompact_Icc
    exact hc.comp (show Continuous (fun v : (ℝ × ℝ) × ℝ => (v.1.1, v.2 * v.1.2)) by fun_prop)
  unfold stationPhaseArea
  simp_rw [hInner, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply Complex.continuous_im.comp
  apply continuous_parametric_integral_of_continuous (μ := volume) _ isCompact_Icc
  exact hc.mul (Complex.continuous_conj.comp (continuous_snd.smul hInt))

local notation "a₁" => (3 / 1024 : ℝ)
local notation "a₂" => (511 / 1024 : ℝ)
local notation "a₃" => (513 / 1024 : ℝ)
local notation "a₄" => (1021 / 1024 : ℝ)

private theorem stationPhase_left (z : ℝ) : EqOn (stationThreePhaseExponential z) (fun _ => cis z) (Icc a₁ a₂) := by
  intro t ht
  obtain ⟨hl, hu⟩ := ht
  have h₁ : stationStepRadius ≤ t - 2 * stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₂ : t - 1 / 2 ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₃ : t - (1 - 2 * stationStepRadius) ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  unfold stationThreePhaseExponential stationThreePhase
  rw [stationStep_one h₁, stationStep_zero h₂, stationStep_zero h₃]
  ring_nf

private theorem stationPhase_right (z : ℝ) : EqOn (stationThreePhaseExponential z)
    (fun _ => cis (3 * Real.pi - z)) (Icc a₃ a₄) := by
  intro t ht
  obtain ⟨hl, hu⟩ := ht
  have h₁ : stationStepRadius ≤ t - 2 * stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  have h₂ : stationStepRadius ≤ t - 1 / 2 := by norm_num [stationStepRadius] at *; linarith
  have h₃ : t - (1 - 2 * stationStepRadius) ≤ -stationStepRadius := by norm_num [stationStepRadius] at *; linarith
  unfold stationThreePhaseExponential stationThreePhase
  rw [stationStep_one h₁, stationStep_one h₂, stationStep_zero h₃]
  ring_nf

private theorem stationPhaseArea_approximation (z : ℝ) :
    |stationPhaseArea (stationThreePhaseExponential z) 0 1 - Real.sin (3 * Real.pi - 2 * z) / 4| ≤
      16 / 1024 := by
  let f := stationThreePhaseExponential z
  let A := stationPhaseArea f
  let J := fun a b : ℝ => ∫ t in a..b, f t
  let cross := fun a b c d : ℝ => (J a b * conj (J c d)).im
  have hf : Continuous f := stationThreePhaseExponential_continuous.comp
    (continuous_const.prodMk continuous_id)
  have hNorm : ∀ t, ‖f t‖ ≤ 1 := stationThreePhaseExponential_norm z
  have hInt (a b : ℝ) (h : a ≤ b) : ‖J a b‖ ≤ b - a := stationPhaseIntegral_norm hf hNorm h
  have hCross {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) : |cross a b c d| ≤ (b - a) * (d - c) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    change ‖J a b * conj (J c d)‖ ≤ _
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hInt a b hab) (hInt c d hcd) (norm_nonneg _) (sub_nonneg.mpr hab)
  have hArea {a b : ℝ} (hab : a ≤ b) : |A a b| ≤ (b - a) ^ 2 := stationPhaseArea_abs_le hf hNorm hab
  have hLeft : A a₁ a₂ = 0 :=
    (stationPhaseArea_congr (by norm_num) (stationPhase_left z)).trans (stationPhaseArea_const _ _ _)
  have hRight : A a₃ a₄ = 0 :=
    (stationPhaseArea_congr (by norm_num) (stationPhase_right z)).trans (stationPhaseArea_const _ _ _)
  have hJLeft : J a₁ a₂ = ((a₂ - a₁ : ℝ) : ℂ) * cis z := by
    dsimp only [J]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : a₁ ≤ a₂) ▸ stationPhase_left z),
      intervalIntegral.integral_const, Complex.real_smul]
  have hJRight : J a₃ a₄ = ((a₄ - a₃ : ℝ) : ℂ) * cis (3 * Real.pi - z) := by
    dsimp only [J]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by norm_num : a₃ ≤ a₄) ▸ stationPhase_right z),
      intervalIntegral.integral_const, Complex.real_smul]
  have hPlateau : cross a₃ a₄ a₁ a₂ = (a₄ - a₃) * (a₂ - a₁) * Real.sin (3 * Real.pi - 2 * z) := by
    dsimp only [cross]
    rw [hJLeft, hJRight, map_mul, Complex.conj_ofReal, stationCis_conj]
    rw [show ((a₄ - a₃ : ℝ) : ℂ) * cis (3 * Real.pi - z) * (((a₂ - a₁ : ℝ) : ℂ) * cis (-z)) =
      (((a₄ - a₃) * (a₂ - a₁) : ℝ) : ℂ) * cis (3 * Real.pi - 2 * z) from by
        rw [show 3 * Real.pi - 2 * z = (3 * Real.pi - z) + (-z) by ring, stationCis_add, Complex.ofReal_mul]
        ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, stationCis_im]
  have hSplit : cross a₃ a₄ 0 a₃ = cross a₃ a₄ 0 a₁ + cross a₃ a₄ a₁ a₂ + cross a₃ a₄ a₂ a₃ := by
    dsimp only [cross, J]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a₂) (hf.intervalIntegrable a₂ a₃),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a₁) (hf.intervalIntegrable a₁ a₂)]
    simp only [map_add, mul_add, Complex.add_im]
  have hDecomp : A 0 1 = A 0 a₁ + cross a₁ a₂ 0 a₁ + A a₂ a₃ + cross a₂ a₃ 0 a₂ +
      cross a₃ a₄ 0 a₁ + cross a₃ a₄ a₁ a₂ + cross a₃ a₄ a₂ a₃ + A a₄ 1 + cross a₄ 1 0 a₄ := by
    change stationPhaseArea f 0 1 = _
    rw [stationPhaseArea_add hf 0 a₄ 1, stationPhaseArea_add hf 0 a₃ a₄,
      stationPhaseArea_add hf 0 a₂ a₃, stationPhaseArea_add hf 0 a₁ a₂]
    change A 0 a₁ + A a₁ a₂ + cross a₁ a₂ 0 a₁ + A a₂ a₃ + cross a₂ a₃ 0 a₂ +
      A a₃ a₄ + cross a₃ a₄ 0 a₃ + A a₄ 1 + cross a₄ 1 0 a₄ = _
    rw [hLeft, hRight, hSplit]
    ring
  change |A 0 1 - _| ≤ _
  rw [hDecomp, hPlateau, abs_le]
  have h0 := abs_le.mp (hArea (a := 0) (b := a₁) (by norm_num))
  have h1 := abs_le.mp (hCross (a := a₁) (b := a₂) (c := 0) (d := a₁) (by norm_num) (by norm_num))
  have h2 := abs_le.mp (hArea (a := a₂) (b := a₃) (by norm_num))
  have h3 := abs_le.mp (hCross (a := a₂) (b := a₃) (c := 0) (d := a₂) (by norm_num) (by norm_num))
  have h4 := abs_le.mp (hCross (a := a₃) (b := a₄) (c := 0) (d := a₁) (by norm_num) (by norm_num))
  have h5 := abs_le.mp (hCross (a := a₃) (b := a₄) (c := a₂) (d := a₃) (by norm_num) (by norm_num))
  have h6 := abs_le.mp (hArea (a := a₄) (b := 1) (by norm_num))
  have h7 := abs_le.mp (hCross (a := a₄) (b := 1) (c := 0) (d := a₄) (by norm_num) (by norm_num))
  have h8 := Real.sin_le_one (3 * Real.pi - 2 * z)
  have h9 := Real.neg_one_le_sin (3 * Real.pi - 2 * z)
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8, h9]

private theorem exists_stationArea_zero : ∃ z ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4),
    stationPhaseArea (stationThreePhaseExponential z) 0 1 = 0 := by
  let B := fun z => stationPhaseArea (stationThreePhaseExponential z) 0 1
  have hCont : Continuous B := stationPhaseArea_continuous_param stationThreePhaseExponential_continuous
  have hlo := abs_le.mp (stationPhaseArea_approximation (3 * Real.pi / 4))
  have hhi := abs_le.mp (stationPhaseArea_approximation (5 * Real.pi / 4))
  have hSinLo : Real.sin (3 * Real.pi - 2 * (3 * Real.pi / 4)) = -1 := by
    rw [show 3 * Real.pi - 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hSinHi : Real.sin (3 * Real.pi - 2 * (5 * Real.pi / 4)) = 1 := by
    rw [show 3 * Real.pi - 2 * (5 * Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hSinLo] at hlo
  rw [hSinHi] at hhi
  have hNeg : B (3 * Real.pi / 4) ≤ 0 := by linarith only [hlo.2]
  have hPos : 0 ≤ B (5 * Real.pi / 4) := by linarith only [hhi.1]
  exact (intermediate_value_Icc (by linarith [Real.pi_pos]) hCont.continuousOn) ⟨hNeg, hPos⟩

end QG.Scalar.Measurements.Stations
