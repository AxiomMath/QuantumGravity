import QG.Scalar.BlackHoles.Records.Histories.Paths
import QG.Canonical.AppliedControls
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Differentiation of the actual causal route mean with its fixed delay. -/

noncomputable section
open scoped Convolution
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven MeasureTheory

variable {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem routeDelay_compact (L : Route t) : HasCompactSupport L.delay :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (L.kernel.2.2.2.trans Set.Ioo_subset_Icc_self)

private theorem meanEnergy_locallyIntegrable (hR : 0 < R) : LocallyIntegrable (meanEnergy t) volume := by
  apply (locallyIntegrable_const (massLevel d R s₀)).mono
    (meanEnergy_antitone t hR).measurable.aestronglyMeasurable
  exact ae_of_all _ fun q => by
    have hq := meanEnergy_bounds t hR q
    simpa only [Real.norm_of_nonneg hq.1, Real.norm_of_nonneg (hq.1.trans hq.2)] using hq.2

theorem routeMean_contDiff (L : Route t) (hR : 0 < R) (n : ℕ) : ContDiff ℝ n L.m := by
  have heq : L.m = meanEnergy t ⋆[ContinuousLinearMap.mul ℝ ℝ] L.delay := by
    funext q
    rw [L.smooth, convolution_mul_swap]
    exact integral_congr_ae (ae_of_all _ fun s => mul_comm _ _)
  rw [heq]
  exact (routeDelay_compact L).contDiff_convolution_right _ (meanEnergy_locallyIntegrable hR)
    (L.kernel.1 n)

theorem routeMean_hasDerivAt (L : Route t) (hR : 0 < R) (q : ℝ) :
    HasDerivAt L.m (∫ s, deriv L.delay s * meanEnergy t (q - s)) q := by
  have heq : L.m = L.delay ⋆[ContinuousLinearMap.mul ℝ ℝ] meanEnergy t := by
    funext q
    rw [L.smooth]
    rfl
  rw [heq]
  exact (routeDelay_compact L).hasDerivAt_convolution_left _ (L.kernel.1 1)
    (meanEnergy_locallyIntegrable hR) q

theorem routeMean_deriv_norm_le (L : Route t) (hR : 0 < R) (q : ℝ) :
    ‖deriv L.m q‖ ≤ massLevel d R s₀ * (∫ s, ‖deriv L.delay s‖) := by
  rw [(routeMean_hasDerivAt L hR q).deriv, ← integral_const_mul]
  have hi : Integrable (deriv L.delay) :=
    ((L.kernel.1 1).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (routeDelay_compact L).deriv
  have hmeas : Measurable (fun s => meanEnergy t (q - s)) :=
    (meanEnergy_antitone t hR).measurable.comp (measurable_const.sub measurable_id)
  have hM (s : ℝ) : ‖meanEnergy t (q - s)‖ ≤ massLevel d R s₀ := by
    have hb := meanEnergy_bounds t hR (q - s)
    simpa only [Real.norm_of_nonneg hb.1] using hb.2
  have hI := hi.norm.const_mul (massLevel d R s₀)
  have hdom (s : ℝ) : ‖deriv L.delay s * meanEnergy t (q - s)‖ ≤
      massLevel d R s₀ * ‖deriv L.delay s‖ := by
    rw [norm_mul, mul_comm (massLevel d R s₀)]
    exact mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _)
  have hJ : Integrable (fun s => deriv L.delay s * meanEnergy t (q - s)) :=
    hI.mono' (hi.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) (ae_of_all _ hdom)
  exact (norm_integral_le_integral_norm _).trans (integral_mono hJ.norm hI hdom)

open QG.Canonical.AppliedControls (delayKernel)

theorem delayKernel_deriv_integral {density : ℝ → ℝ}
    (hDensity : Differentiable ℝ density) (hR : 0 < R) :
    (∫ s, ‖deriv (delayKernel density R) s‖) =
      (∫ s, ‖deriv density s‖) / R ^ (5/2 : ℝ) := by
  let width := R ^ (5/2 : ℝ)
  have hwidth : 0 < width := Real.rpow_pos_of_pos hR _
  have hd (s : ℝ) : deriv (delayKernel density R) s = deriv density (s / width) / width ^ 2 := by
    have hs := (((hDensity (s / width)).hasDerivAt.comp s
      ((hasDerivAt_id' s).div_const width)).div_const width).deriv
    change deriv (delayKernel density R) s = _
    unfold delayKernel
    change deriv (fun s => density (s / width) / width) s = _
    rw [show deriv (fun s => density (s / width) / width) s =
      deriv density (s / width) * (1 / width) / width from hs]
    ring
  simp_rw [hd, norm_div, Real.norm_of_nonneg (sq_nonneg width), integral_div, div_eq_inv_mul _ width]
  rw [Measure.integral_comp_mul_left (fun s => ‖deriv density s‖), inv_inv,
    abs_of_pos hwidth, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
  change width * (∫ s, ‖deriv density s‖) * (width ^ 2)⁻¹ =
    (∫ s, ‖deriv density s‖) * width⁻¹
  field_simp [hwidth.ne']

theorem routeMean_deriv_norm_le_scaled (L : Route t) (hR : 0 < R) (q : ℝ) {density : ℝ → ℝ}
    (hDensity : Differentiable ℝ density) (hdelay : L.delay = delayKernel density R) :
    ‖deriv L.m q‖ ≤ massLevel d R s₀ * ((∫ s, ‖deriv density s‖) / R ^ (5/2 : ℝ)) := by
  simpa only [hdelay, delayKernel_deriv_integral hDensity hR] using routeMean_deriv_norm_le L hR q

end QG.Scalar.Records
