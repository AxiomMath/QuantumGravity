import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The first absolute moment of the translated position-window kernel. -/

noncomputable section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false

private theorem space3_finrank : Module.finrank ℝ Space3 = 3 := by
  simp [finrank_euclideanSpace]

private theorem trial_window_dilate {A : ℝ} (hA : 0 < A) (p k : Space3) :
    trialWindowKernel (fun y => trialPositionBump (A⁻¹ • y)) 0 p k =
      (A ^ 3 : ℝ) • trialWindowKernel trialPositionBump 0 0 (A • (k - p)) := by
  let f (y : Space3) := (trialPositionBump y : ℂ) * cis ⟪y, A • (k - p)⟫_ℝ
  have hphase (y : Space3) : ⟪A⁻¹ • y, A • (k - p)⟫_ℝ = ⟪y, k - p⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  have hscale : (∫ y, f (A⁻¹ • y)) = (A ^ 3 : ℝ) • ∫ y, f y := by
    simpa only [space3_finrank] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) f hA.le
  simp only [trialWindowKernel, sub_zero]
  rw [show (fun y : Space3 => (trialPositionBump (A⁻¹ • y) : ℂ) * cis ⟪y, k - p⟫_ℝ) =
      (fun y => f (A⁻¹ • y)) by
    funext y
    simp only [f, hphase]]
  change (trialFourierScale : ℂ)^2 * (∫ y, f (A⁻¹ • y)) =
    (A ^ 3 : ℝ) • ((trialFourierScale : ℂ)^2 * ∫ y, f y)
  rw [hscale, Complex.real_smul, Complex.real_smul]
  exact mul_left_comm _ _ _

private theorem trial_window_unscaled_moment :
    Continuous (fun z : Space3 => ‖trialWindowKernel trialPositionBump 0 0 z‖ * ‖z‖) ∧
    Integrable (fun z : Space3 => ‖trialWindowKernel trialPositionBump 0 0 z‖ * ‖z‖) := by
  let f (y : Space3) := (trialPositionBump y : ℂ)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hy (by simp only [f, trialPositionBump_zero h.le, Complex.ofReal_zero])
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    (contDiff_infty.mpr trialPositionBump_contDiff)
  let v : 𝓢(Space3, ℂ) := hc.toSchwartzMap hf
  let B : 𝓢(Space3, ℂ) := 𝓕⁻ v
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hkernel (z : Space3) :
      trialWindowKernel trialPositionBump 0 0 z = (trialFourierScale : ℂ)^2 * B (a • z) := by
    change _ = (trialFourierScale : ℂ)^2 * (𝓕⁻ v) (a • z)
    rw [trialWindowKernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [sub_zero]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change f y * cis ⟪y, z⟫_ℝ = Complex.exp (↑(2 * Real.pi * ⟪y, a • z⟫_ℝ) * Complex.I) • f y
    have hphase : 2 * Real.pi * ⟪y, a • z⟫_ℝ = ⟪y, z⟫_ℝ := by
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0),
        one_mul]
    rw [hphase, cis, smul_eq_mul]
    rw [mul_comm (f y), mul_comm Complex.I]
  constructor
  · simp only [hkernel]
    exact (continuous_const.mul (B.continuous.comp (continuous_id.const_smul a))).norm.mul
      continuous_norm
  · let c : ℝ := ‖(trialFourierScale : ℂ)^2‖
    refine (((B.integrable_pow_mul volume 1).comp_smul ha.ne').const_mul (c * a⁻¹)).congr
      (ae_of_all _ fun z => ?_)
    change (c * a⁻¹) * (‖a • z‖ ^ 1 * ‖B (a • z)‖) =
      ‖trialWindowKernel trialPositionBump 0 0 z‖ * ‖z‖
    rw [hkernel, norm_mul, pow_one, norm_smul, Real.norm_of_nonneg ha.le]
    change _ = c * ‖B (a • z)‖ * ‖z‖
    calc
      _ = (a⁻¹ * a) * (c * ‖B (a • z)‖ * ‖z‖) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]

/-- The first absolute moment of the translated window kernel has a
nonnegative measurable envelope on momentum differences with mass at most
`C / A` for Lebesgue measure. The constant is uniform in the window centre
and both momenta and depends only on the fixed bump and Fourier normalization. -/
theorem trial_window_kernel_first_moment :
    ∃ C ≥ (0 : ℝ), ∀ A > (0 : ℝ), ∃ F : Space3 → ℝ,
      (∀ z, 0 ≤ F z) ∧ Measurable F ∧ Integrable F ∧
      (∫ z, F z) ≤ C / A ∧
      ∀ b p k,
        ‖trialWindowKernel (fun s => trialPositionBump (A⁻¹ • s)) b p k‖ * ‖k - p‖
          ≤ F (k - p) := by
  let G (z : Space3) := ‖trialWindowKernel trialPositionBump 0 0 z‖ * ‖z‖
  have hG₀ (z : Space3) : 0 ≤ G z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ⟨hG, hGi⟩ : Continuous G ∧ Integrable G := trial_window_unscaled_moment
  refine ⟨∫ z, G z, integral_nonneg hG₀, fun A hA => ?_⟩
  refine ⟨fun z => A ^ 2 * G (A • z), fun z => mul_nonneg (sq_nonneg _) (hG₀ _),
    (continuous_const.mul (hG.comp (continuous_id.const_smul A))).measurable,
    (hGi.comp_smul hA.ne').const_mul _, ?_, ?_⟩
  · apply le_of_eq
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume G A (hR := hA.le),
      space3_finrank, smul_eq_mul]
    rw [← mul_assoc, ← div_eq_mul_inv, pow_succ A 2, div_mul_eq_div_div,
      div_self (pow_ne_zero _ hA.ne'), one_div, div_eq_mul_inv, mul_comm]
  · intro b p k
    apply le_of_eq
    rw [trialWindowKernel_translate, norm_mul, norm_cis_delay, one_mul, trial_window_dilate hA,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ A ^ 3)]
    dsimp only [G]
    rw [norm_smul, Real.norm_of_nonneg hA.le]
    ring

end QG.Scalar.Fields
