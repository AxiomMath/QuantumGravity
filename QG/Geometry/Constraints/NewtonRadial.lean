import QG.Geometry.Constraints.RadialTest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The radial representation of the Newton kernel against a continuous L¹ source. -/

noncomputable section
open MeasureTheory Filter Metric Set

namespace QG.Geometry
open ScalarModel

private theorem newton_integrable {f : Function3} (hc : Continuous f) (hi : Integrable f) :
    Integrable (fun x => f x / ‖x‖) := by
  have hm : AEStronglyMeasurable (fun x => f x / ‖x‖) volume :=
    (hc.measurable.div continuous_norm.measurable).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space3) 1), integrableOn_union]
  constructor
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) 1).bddAbove_image hc.norm.continuousOn
    refine integrableOn_ball_of_norm_le_rpow (C := C) (α := 1)
      (by simp [Space3]) (by norm_num [Space3]) ?_ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_div, Real.norm_of_nonneg (norm_nonneg x), div_eq_mul_inv, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (hC ⟨x, ball_subset_closedBall hx, rfl⟩)
      (inv_nonneg.mpr (norm_nonneg x))
  · refine hi.norm.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have h₁ : 1 ≤ ‖x‖ := by simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
    rw [norm_div, Real.norm_of_nonneg (norm_nonneg x)]
    exact div_le_self (norm_nonneg (f x)) h₁

private theorem inverse_square_rpow (r : ℝ) : (r ^ 2)⁻¹ = r ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  rfl

private theorem inverse_square_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Ioi s) ∧
      (∫ r in Ioi s, (r ^ 2)⁻¹) = s⁻¹ := by
  simp only [inverse_square_rpow]
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) hs, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) hs]
  norm_num [Real.rpow_neg_one]

private theorem newton_row {s : ℝ} (hs : 0 < s) (a : ℝ) :
    let ν := volume.restrict (Ioi (0 : ℝ))
    Integrable ((Ioi s).indicator (fun r => a / r ^ 2)) ν ∧
      (∫ r, (Ioi s).indicator (fun r => a / r ^ 2) r ∂ν) = a / s := by
  have hr : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi s) = volume.restrict (Ioi s) :=
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hs.le)
  obtain ⟨hi, he⟩ := inverse_square_Ioi hs
  dsimp only
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, hr]
    simpa only [div_eq_mul_inv] using hi.const_mul a
  · rw [integral_indicator measurableSet_Ioi, hr]
    simp only [div_eq_mul_inv, integral_const_mul, he]

theorem newton_radial {f : Function3} (hc : Continuous f) (hi : Integrable f) :
    Integrable (fun x => f x / ‖x‖) ∧
      IntegrableOn (fun r : ℝ => (∫ x in ball 0 r, f x) / r ^ 2) (Ioi 0) ∧
      (∫ x, f x / ‖x‖) = ∫ r in Ioi (0 : ℝ), (∫ x in ball 0 r, f x) / r ^ 2 := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (x : Space3) (r : ℝ) := (Ioi ‖x‖).indicator (fun r => f x / r ^ 2) r
  have hW := newton_integrable hc hi
  have hne : ∀ᵐ x ∂(volume : Measure Space3), x ≠ 0 := by
    simp [ae_iff]
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) := by
    change AEStronglyMeasurable ({z : Space3 × ℝ | ‖z.1‖ < z.2}.indicator
      (fun z => f z.1 / z.2 ^ 2)) (volume.prod ν)
    have hk : Measurable (fun z : Space3 × ℝ => f z.1 / z.2 ^ 2) :=
      (hc.measurable.comp measurable_fst).div (measurable_snd.pow_const _)
    exact (hk.indicator (measurableSet_lt measurable_fst.norm measurable_snd)).aestronglyMeasurable
  have hN : (fun x => ∫ r, ‖F x r‖ ∂ν) =ᵐ[volume] fun x => ‖f x / ‖x‖‖ := by
    filter_upwards [hne] with x hx
    have he (r : ℝ) : ‖F x r‖ = (Ioi ‖x‖).indicator (fun r => ‖f x‖ / r ^ 2) r := by
      by_cases hr : ‖x‖ < r <;>
        simp [F, Set.indicator, hr, norm_div, Real.norm_of_nonneg (sq_nonneg r)]
    simp only [he, norm_div, Real.norm_of_nonneg (norm_nonneg x)]
    exact (newton_row (norm_pos_iff.mpr hx) ‖f x‖).2
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨?_, hW.norm.congr hN.symm⟩
    filter_upwards [hne] with x hx
    exact (newton_row (norm_pos_iff.mpr hx) (f x)).1
  have hrow : (fun x => ∫ r, F x r ∂ν) =ᵐ[volume] fun x => f x / ‖x‖ := by
    filter_upwards [hne] with x hx
    exact (newton_row (norm_pos_iff.mpr hx) (f x)).2
  have hcol (r : ℝ) : (∫ x, F x r) = (∫ x in ball 0 r, f x) / r ^ 2 := by
    have he : (fun x => F x r) = (ball 0 r).indicator (fun x => f x / r ^ 2) := by
      funext x
      simp only [F, Set.indicator, mem_Ioi, mem_ball, dist_zero_right]
    rw [he, integral_indicator measurableSet_ball]
    simp only [div_eq_mul_inv, integral_mul_const]
  refine ⟨hW, ?_, ?_⟩
  · have h : Integrable (fun r => ∫ x, F x r) ν := hF.integral_prod_right
    simpa only [IntegrableOn, ν, hcol] using h
  · rw [← integral_congr_ae hrow]
    simpa only [hcol] using integral_integral_swap hF

end QG.Geometry
