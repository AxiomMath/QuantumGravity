import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution

/-! A one-sided frozen L¹ multiplier on the original cylindrical L² measure. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootWeight_sub_le_two carrierRootWeight_measurable carrierRootWeight_nonneg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
open private cylinderConvolutionRaw_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

set_option maxHeartbeats 1800000 in
/-- A frozen weighted L¹ coefficient acts on weighted L² with a
constant of two on the high rate norm, independently of the order. -/
theorem exists_carrierRootMode_convolutionRaw_frozen_one_sided (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (ε : ℝ)
      {f g : PhaseFrequency → ℂ}, Measurable f → Measurable g →
      eLpNorm (carrierRootMode ε m (cylinderConvolutionRaw f g)) 2 phaseFrequencyMeasure ≤
        2 * (eLpNorm f 1 phaseFrequencyMeasure *
          eLpNorm (carrierRootMode ε m g) 2 phaseFrequencyMeasure) +
        C * (eLpNorm (carrierRootMode ε m f) 1 phaseFrequencyMeasure *
          eLpNorm g 2 phaseFrequencyMeasure) := by
  obtain ⟨C,hC,hWeight⟩ := carrierRootWeight_sub_le_two m
  refine ⟨ENNReal.ofReal C,by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC,ENNReal.ofReal_lt_top,?_⟩
  intro ε f g hf hg
  let w := fun p => carrierRootWeight ε p ^ m
  let Vf (p : PhaseFrequency) := (w p : ℂ) * f p
  let Vg (p : PhaseFrequency) := (w p : ℂ) * g p
  let H (p : PhaseFrequency) := (w p : ℂ) * cylinderConvolutionRaw f g p
  let A := (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖Vg p‖ₑ)
  let B := (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖g p‖ₑ)
  have hW := (carrierRootWeight_measurable ε).pow_const m
  have hnon (p : PhaseFrequency) : 0 ≤ w p := pow_nonneg (carrierRootWeight_nonneg ε p) _
  have hVf : Measurable Vf := (Complex.continuous_ofReal.measurable.comp hW).mul hf
  have hVg : Measurable Vg := (Complex.continuous_ofReal.measurable.comp hW).mul hg
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hW).mul (cylinderConvolutionRaw_measurable hf hg)
  have hAf : Measurable (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) := measurable_const.mul hf.enorm
  have hBf : Measurable (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) := measurable_const.mul hVf.enorm
  have hpt (p : PhaseFrequency) : ‖H p‖ₑ ≤ ‖(A+B) p‖ₑ := by
    change ‖(w p : ℂ) * ∫ q, f q * g (p-q) ∂phaseFrequencyMeasure‖ₑ ≤ _
    rw [← integral_const_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [A,B,Pi.add_apply,enorm_eq_self,lconvolution_def,neg_add_eq_sub]
    have hm : Measurable (fun q : PhaseFrequency => (ENNReal.ofReal 2 * ‖f q‖ₑ) * ‖Vg (p-q)‖ₑ) :=
      hAf.mul (hVg.enorm.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm]
    apply lintegral_mono
    intro q
    simp only [← ofReal_norm,Vf,Vg,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hnon p),Real.norm_of_nonneg (hnon q),
      Real.norm_of_nonneg (hnon (p-q))]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (zero_le_one.trans hC),
      ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon q) (norm_nonneg _))),
      ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))
          (mul_nonneg (hnon _) (norm_nonneg _)))
        (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon _) (norm_nonneg _)))
          (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (calc
      _ ≤ (C*w q+2*w (p-q)) * (‖f q‖ * ‖g (p-q)‖) :=
        mul_le_mul_of_nonneg_right (hWeight ε p q) (by positivity)
      _ = _ := by ring)
  change eLpNorm H 2 phaseFrequencyMeasure ≤ 2 *
    (eLpNorm f 1 phaseFrequencyMeasure * eLpNorm Vg 2 phaseFrequencyMeasure) +
    ENNReal.ofReal C * (eLpNorm Vf 1 phaseFrequencyMeasure * eLpNorm g 2 phaseFrequencyMeasure)
  have hScale {z : PhaseFrequency → ℂ} (hz : Measurable z) (b p : ℝ≥0∞) :
      eLpNorm (fun x => b * ‖z x‖ₑ) p phaseFrequencyMeasure ≤ b * eLpNorm z p phaseFrequencyMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_const.mul hz.enorm).aestronglyMeasurable
      (.of_forall (by simp))
  refine (eLpNorm_mono_enorm hH.aestronglyMeasurable hpt).trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
  · change eLpNorm A 2 phaseFrequencyMeasure ≤ _
    refine (cylinderPositiveConv_L2 hAf hVg.enorm).trans ?_
    rw [eLpNorm_enorm _ hVg.aestronglyMeasurable, ← mul_assoc]
    exact mul_le_mul_left (by simpa only [ENNReal.ofReal_ofNat] using hScale hf (ENNReal.ofReal 2) 1) _
  · change eLpNorm B 2 phaseFrequencyMeasure ≤ _
    refine (cylinderPositiveConv_L2 hBf hg.enorm).trans ?_
    rw [eLpNorm_enorm _ hg.aestronglyMeasurable, ← mul_assoc]
    exact mul_le_mul_left (hScale hVf (ENNReal.ofReal C) 1) _

end QG.Scalar.Geometry.AuxiliaryPrice
