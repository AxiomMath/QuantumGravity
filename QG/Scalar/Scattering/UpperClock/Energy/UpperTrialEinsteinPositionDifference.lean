import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
import QG.Scalar.BlackHoles.Records.Outgoing.RotorSpatialAutocorrelation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Difference quotients in physical position and their exact radian
frequency symbols. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Geometry
open QG.Scalar.Records (rotorSpatialInverse)
open private spatialModulate spatialModulate_ae spatialPhase spatialTranslate spatialTranslate_ae
  spatialInverse_modulate from QG.Scalar.BlackHoles.Records.Outgoing.RotorSpatialAutocorrelation

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

private def positionDifference (i : Axis) (h : ℝ) (u : Wave) : Wave :=
  ((h : ℂ)⁻¹) • (spatialTranslate (h • axis i) u - u)

private def frequencyDifference (i : Axis) (h : ℝ) (u : Wave) : Wave :=
  ((h : ℂ)⁻¹) • (spatialModulate (h • axis i) u - u)

private def differenceSymbol (i : Axis) (h : ℝ) (k : Space3) : ℂ :=
  ((h : ℂ)⁻¹) * (cis (h * k i) - 1)

private theorem positionDifference_ae (i : Axis) (h : ℝ) (u : Wave) :
    ⇑(positionDifference i h u) =ᵐ[volume]
      fun b => ((h : ℂ)⁻¹) • (u (b + h • axis i) - u b) := by
  let T := spatialTranslate (h • axis i) u
  filter_upwards [Lp.coeFn_smul ((h : ℂ)⁻¹) (T - u), Lp.coeFn_sub T u,
    spatialTranslate_ae (h • axis i) u] with b hs hd ht
  change ((((h : ℂ)⁻¹) • (T - u)) : Wave) b = _
  rw [hs, Pi.smul_apply, hd, Pi.sub_apply]
  change _ • (T b - _) = _
  rw [show T b = u (b + h • axis i) from ht]

private theorem frequencyDifference_ae (i : Axis) (h : ℝ) (u : Wave) :
    ⇑(frequencyDifference i h u) =ᵐ[volume] fun k => differenceSymbol i h k • u k := by
  let M := spatialModulate (h • axis i) u
  filter_upwards [Lp.coeFn_smul ((h : ℂ)⁻¹) (M - u), Lp.coeFn_sub M u,
    spatialModulate_ae (h • axis i) u] with k hs hd hm
  change ((((h : ℂ)⁻¹) • (M - u)) : Wave) k = _
  rw [hs, Pi.smul_apply, hd, Pi.sub_apply]
  change _ • (M k - _) = _
  rw [show M k = spatialPhase (h • axis i) k • u k from hm]
  have he : spatialPhase (h • axis i) k • u k - u k =
      (spatialPhase (h • axis i) k - 1) • u k := by rw [sub_smul, one_smul]
  rw [he, smul_smul]
  congr 1
  simp [spatialPhase, differenceSymbol, real_inner_smul_right, axis, EuclideanSpace.inner_single_right]

private theorem radianInverse_difference (i : Axis) (h : ℝ) (p : Wave) :
    rotorSpatialInverse V (frequencyDifference i h p) =
      positionDifference i h (rotorSpatialInverse V p) := by
  rw [frequencyDifference, positionDifference, map_smul, map_sub, spatialInverse_modulate]

private theorem differenceSymbol_bound (i : Axis) (h : ℝ) (k : Space3) :
    ‖differenceSymbol i h k‖ ≤ |k i| := by
  rw [differenceSymbol, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, cis,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  calc
    _ ≤ |h|⁻¹ * (2 * |h * k i / 2|) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg h))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = (|h|⁻¹ * |h|) * |k i| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ |k i| := by
      by_cases hh : h = 0
      · simp [hh]
      · rw [inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]

private theorem differenceSymbol_tendsto (i : Axis) (k : Space3) :
    Tendsto (fun h => differenceSymbol i h k) (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.I * (k i : ℂ))) := by
  let C : ℂ := Complex.I * (k i : ℂ)
  have h : HasDerivAt (fun t : ℝ => Complex.exp (C * (t : ℂ))) C (0 : ℝ) := by
    have hC : HasDerivAt (fun t : ℂ => Complex.exp (C * t)) C (0 : ℂ) := by
      simpa only [mul_one, mul_zero, Complex.exp_zero, one_mul] using
        (((hasDerivAt_id' (0 : ℂ)).const_mul C).cexp)
    exact hC.comp_ofReal (z := 0)
  refine h.tendsto_slope_zero.congr fun t => ?_
  rw [differenceSymbol, cis]
  simp only [C, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul, mul_zero,
    Complex.ofReal_zero, Complex.exp_zero]
  ring_nf

/-- Pointwise difference estimates for the actual multiplier. The bounds
also control the translated first difference in the discrete product
rule. They are uniform in the step and its spatial base. -/
theorem trialEinsteinMultiplier_difference {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (s b : Space3) :
    |f (b+s) - f b| ≤ B * ‖s‖ ∧
      |(f (b+s+s) - f (b+s)) - (f (b+s) - f b)| ≤ B * ‖s‖ ^ 2 := by
  have hDiff (x y : Space3) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖y-x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hf.2.1 t)
      (fun t _ => (hf.2.2 t).2.2) (Set.mem_univ x) (Set.mem_univ y)
  have hFirst : ‖f (b+s) - f b‖ ≤ B * ‖(b+s)-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hf.1 t)
      (fun t _ => (hf.2.2 t).2.1) (Set.mem_univ b) (Set.mem_univ (b+s))
  refine ⟨by simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hFirst, ?_⟩
  let g (x : Space3) := f (x+s) - f x
  have hDeriv (x : Space3) : HasFDerivAt g (fderiv ℝ f (x+s) - fderiv ℝ f x) x := by
    have hshift := (hf.1 (x+s)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const s)
    change HasFDerivAt ((fun t => f (t+s)) - f) _ _
    simpa only [id_eq, Function.comp_def, ContinuousLinearMap.comp_id] using
      hshift.sub (hf.1 x).hasFDerivAt
  have hg : ‖g (b+s) - g b‖ ≤ (B * ‖s‖) * ‖(b+s)-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (hDeriv t).differentiableAt)
      (fun t _ => by
        rw [(hDeriv t).fderiv]
        simpa only [add_sub_cancel_left] using hDiff t (t+s))
      (Set.mem_univ b) (Set.mem_univ (b+s))
  simpa only [g, Real.norm_eq_abs, add_sub_cancel_left, pow_two, mul_assoc] using hg

end QG.Scalar.Scattering
