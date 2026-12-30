import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.Convolution

/-! Smoothing a bounded antitone mean by a delay density. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH MeasureTheory
open scoped Convolution

/-- A smooth normalized delay makes the mean continuous and preserves its
antitonicity and pointwise bounds. -/
theorem delayedMean_properties {m delay : ℝ → ℝ} {M b : ℝ}
    (hm_anti : Antitone m) (hm_nonneg : ∀ x, 0 ≤ m x) (hm_le : ∀ x, m x ≤ M)
    (hdelay : smoothDensity delay 0 b) :
    Continuous (fun q => ∫ s, delay s * m (q - s)) ∧
      Antitone (fun q => ∫ s, delay s * m (q - s)) ∧
      ∀ q, (∫ s, delay s * m (q - s)) ∈ Set.Icc 0 M := by
  have hdc : Continuous delay := (hdelay.1 0).continuous
  have hcompact : HasCompactSupport delay :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (hdelay.2.2.2.trans Set.Ioo_subset_Icc_self)
  have hdi : Integrable delay := hdc.integrable_of_hasCompactSupport hcompact
  have hm_meas : Measurable m := hm_anti.measurable
  have hM : 0 ≤ M := (hm_nonneg 0).trans (hm_le 0)
  have hlocal : LocallyIntegrable m volume := by
    apply (locallyIntegrable_const M).mono hm_meas.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      simpa only [Real.norm_of_nonneg (hm_nonneg s), Real.norm_of_nonneg hM] using hm_le s
  have hi (q : ℝ) : Integrable (fun s => delay s * m (q - s)) := by
    refine (hdi.mul_const M).mono'
      (hdc.measurable.mul (hm_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hdelay.2.1 s) (hm_nonneg (q - s)))]
    exact mul_le_mul_of_nonneg_left (hm_le _) (hdelay.2.1 s)
  refine ⟨?_, ?_, ?_⟩
  · have hconvolution : Continuous (m ⋆[ContinuousLinearMap.mul ℝ ℝ] delay) :=
      hcompact.continuous_convolution_right _ hlocal hdc
    have heq : (m ⋆[ContinuousLinearMap.mul ℝ ℝ] delay) =
        fun q => ∫ s, delay s * m (q - s) := by
      funext q
      rw [convolution_mul_swap]
      simp only [mul_comm]
    rwa [heq] at hconvolution
  · intro x y hxy
    exact integral_mono (hi y) (hi x) fun s =>
      mul_le_mul_of_nonneg_left (hm_anti (sub_le_sub_right hxy s)) (hdelay.2.1 s)
  · intro q
    refine ⟨integral_nonneg (fun s => mul_nonneg (hdelay.2.1 s) (hm_nonneg _)), ?_⟩
    calc
      (∫ s, delay s * m (q - s)) ≤ ∫ s, delay s * M :=
        integral_mono (hi q) (hdi.mul_const M) fun s =>
          mul_le_mul_of_nonneg_left (hm_le _) (hdelay.2.1 s)
      _ = M := by rw [integral_mul_const, hdelay.2.2.1, one_mul]

end QG.Scalar.Records
