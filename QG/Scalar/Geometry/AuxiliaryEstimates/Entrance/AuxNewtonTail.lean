import QG.Geometry.Constraints.NewtonPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The final physical-space Newton tail estimate for an integrable
source with cubic pointwise decay. -/

noncomputable section
open Filter MeasureTheory Set Metric

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel

def truncatedNewtonKernel (R : ℝ) : Space3 → ℝ :=
  (ball (0 : Space3) R).indicator (fun y => ‖y‖⁻¹)

def newtonBallConstant : ℝ :=
  3 * (volume : Measure Space3).real (ball 0 1) / 2

theorem truncatedNewtonKernel_integrable (R : ℝ) : Integrable (truncatedNewtonKernel R) := by
  unfold truncatedNewtonKernel
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
    (by simp [Space3]) (by norm_num [Space3]) ?_ continuous_norm.measurable.inv.aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), Real.rpow_neg_one, one_mul]

theorem integral_truncatedNewtonKernel {R : ℝ} (hR : 0 < R) :
    (∫ y, truncatedNewtonKernel R y) = newtonBallConstant * R^2 := by
  have he : truncatedNewtonKernel R = fun y : Space3 =>
      (Iio R).indicator Inv.inv ‖y‖ := by
    funext y
    simp [truncatedNewtonKernel, Set.indicator, mem_ball, dist_zero_right]
  rw [he, integral_fun_norm_addHaar volume]
  have hf : (fun y : ℝ => y ^ (Module.finrank ℝ Space3 - 1) • (Iio R).indicator Inv.inv y)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] (Iio R).indicator id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0 < y := hy
    by_cases hyR : y < R
    · have hyMem : y ∈ Iio R := hyR
      simp only [Space3, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
        indicator_of_mem hyMem, id_eq, pow_two]
      exact mul_inv_cancel_right₀ hp.ne' y
    · simp [indicator_of_notMem (show y ∉ Iio R from hyR)]
  rw [integral_congr_ae hf, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  simp [newtonBallConstant, Space3, id_eq]
  ring

/-- A kernel bounded by C divided by distance sends an integrable source
with exterior r⁻³ bound to an r⁻¹ tail. The constant depends on its L¹ mass
and exterior pointwise bound. This includes the scalar Newton kernel. -/
theorem newton_tail {K f : Function3} {C D R₀ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : Integrable f) (hKm : Measurable K)
    (hK : ∀ z, ‖K z‖ ≤ C * ‖z‖⁻¹)
    (hdecay : ∀ᵐ y ∂volume, R₀ ≤ ‖y‖ → ‖f y‖ ≤ D / ‖y‖^3)
    (x : Space3) (hx : 0 < ‖x‖) (hfar : R₀ ≤ ‖x‖/2) :
    Integrable (fun y => K (x-y) * f y) ∧
    ‖∫ y, K (x-y) * f y‖ ≤
      (C * (2 * (∫ y, ‖f y‖) + 2 * newtonBallConstant * D)) / ‖x‖ := by
  let R := ‖x‖ / 2
  have hR : 0 < R := half_pos hx
  let N (y : Space3) := truncatedNewtonKernel R (x-y)
  have hiN : Integrable N :=
    ((volume : Measure Space3).measurePreserving_sub_left x).integrable_comp_of_integrable
      (truncatedNewtonKernel_integrable R)
  have hNi : (∫ y, N y) = newtonBallConstant * R^2 := by
    calc
      _ = ∫ y, truncatedNewtonKernel R y :=
        ((volume : Measure Space3).measurePreserving_sub_left x).integral_comp
          (MeasurableEquiv.subLeft x).measurableEmbedding _
      _ = _ := integral_truncatedNewtonKernel hR
  let F (y : Space3) := (C / R) * ‖f y‖ + (C * D / R^3) * N y
  have hiF : Integrable F := (hf.norm.const_mul _).add (hiN.const_mul _)
  have hmajor : ∀ᵐ y ∂volume, ‖K (x-y) * f y‖ ≤ F y := by
    filter_upwards [hdecay] with y hy
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hK (x-y)) (norm_nonneg _)).trans ?_
    by_cases hb : ‖x-y‖ < R
    · have hyfar : R ≤ ‖y‖ := by
        have ht : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x-y) y
        dsimp [R] at hb ⊢
        linarith
      have hfy : ‖f y‖ ≤ D / R^3 := (hy (hfar.trans hyfar)).trans
        (div_le_div_of_nonneg_left hD (pow_pos hR 3) (pow_le_pow_left₀ hR.le hyfar 3))
      have hN : N y = ‖x-y‖⁻¹ := by
        simp [N, truncatedNewtonKernel, Set.indicator, mem_ball, dist_zero_right, hb]
      calc
        _ ≤ (C * ‖x-y‖⁻¹) * (D / R^3) := by gcongr
        _ = (C * D / R^3) * N y := by rw [hN]; ring
        _ ≤ F y := le_add_of_nonneg_left (by positivity)
    · have hN : N y = 0 := by simp [N, truncatedNewtonKernel, Set.indicator, mem_ball, dist_zero_right, hb]
      have hinv : ‖x-y‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR (le_of_not_gt hb)
      calc
        _ ≤ (C * R⁻¹) * ‖f y‖ := by gcongr
        _ = F y := by simp [F, hN, div_eq_mul_inv]
  have hmeas : AEStronglyMeasurable (fun y => K (x-y) * f y) volume :=
    (hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine ⟨hiF.mono' hmeas hmajor, (norm_integral_le_of_norm_le hiF hmajor).trans_eq ?_⟩
  change (∫ y, (C / R) * ‖f y‖ + (C * D / R^3) * N y) = _
  rw [integral_add (hf.norm.const_mul _) (hiN.const_mul _), integral_const_mul, integral_const_mul, hNi]
  dsimp [R]
  field_simp

theorem scalar_newton_tail {f : Function3} {D R₀ : ℝ} (hD : 0 ≤ D) (hf : Integrable f)
    (hdecay : ∀ᵐ y ∂volume, R₀ ≤ ‖y‖ → ‖f y‖ ≤ D / ‖y‖^3)
    (x : Space3) (hx : 0 < ‖x‖) (hfar : R₀ ≤ ‖x‖/2) :
    Integrable (fun y => f y / (4 * Real.pi * ‖x-y‖)) ∧
      ‖QG.Geometry.newton f x‖ ≤ ((4 * Real.pi)⁻¹ *
        (2 * (∫ y, ‖f y‖) + 2 * newtonBallConstant * D)) / ‖x‖ := by
  let C := (4 * Real.pi)⁻¹
  let K : Function3 := fun z => C * ‖z‖⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK (z : Space3) : ‖K z‖ ≤ C * ‖z‖⁻¹ := by
    change ‖C * ‖z‖⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hC (inv_nonneg.mpr (norm_nonneg _)))]
  have hKm : Measurable K := by unfold K; fun_prop
  have h := newton_tail hC hD hf hKm hK hdecay x hx hfar
  have he (y : Space3) : K (x-y) * f y = f y / (4 * Real.pi * ‖x-y‖) := by
    simp only [K, C, div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [he, QG.Geometry.newton, C] using h

end QG.Scalar.Geometry.AuxiliaryPrice
