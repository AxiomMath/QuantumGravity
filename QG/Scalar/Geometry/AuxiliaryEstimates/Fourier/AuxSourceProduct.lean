import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBounds
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Bounded convolution on weighted harmonic source spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1000000

private theorem sourceProduct_congr {f f' g g' : ModeDensity}
    (hf : ∀ l, f l =ᵐ[volume] f' l) (hg : ∀ l, g l =ᵐ[volume] g' l) :
    normalizedModeProduct f g = normalizedModeProduct f' g' := by
  funext l k
  unfold normalizedModeProduct modeProduct
  congr 1
  apply tsum_congr
  intro m
  exact congrFun (convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (hf m) (hg (l-m))) k

private theorem normalizedModeProduct_smul_left (a : ℂ) (f g : ModeDensity) :
    normalizedModeProduct (a • f) g = a • normalizedModeProduct f g := by
  funext l k
  simp only [normalizedModeProduct, modeProduct, modePair, convolution_def, ContinuousLinearMap.mul_apply',
    Pi.smul_apply, smul_eq_mul, mul_assoc a, integral_const_mul, tsum_mul_left]
  ring

private theorem normalizedModeProduct_smul_right (a : ℂ) (f g : ModeDensity) :
    normalizedModeProduct f (a • g) = a • normalizedModeProduct f g := by
  funext l k
  simp only [normalizedModeProduct, modeProduct, modePair, convolution_def, ContinuousLinearMap.mul_apply',
    Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul, tsum_mul_left]

private theorem sourceProduct_bound_finite (s : ℕ) : normalizedProductConstant s < ∞ :=
  ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top

private theorem sourceProduct_norm_le (s : ℕ) (f g : HarmonicLp 1) :
    modeSourceNorm s 1 (normalizedModeProduct (sourceDensity s f) (sourceDensity s g)) ≤
      normalizedProductConstant s * (‖f‖ₑ * ‖g‖ₑ) := by
  rw [← modeSourceNorm_sourceDensity s f, ← modeSourceNorm_sourceDensity s g]
  exact normalizedModeYoung_L1 s (sourceDensity_measurable s f) (sourceDensity_measurable s g)

private def sourceProduct (s : ℕ) (f g : HarmonicLp 1) : HarmonicLp 1 :=
  sourceOfMode ((sourceProduct_norm_le s f g).trans_lt
    (ENNReal.mul_lt_top (sourceProduct_bound_finite s) (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)))

private theorem sourceDensity_sourceProduct (s : ℕ) (f g : HarmonicLp 1) (l : ℤ) :
    sourceDensity s (sourceProduct s f g) l =ᵐ[volume]
      normalizedModeProduct (sourceDensity s f) (sourceDensity s g) l :=
  sourceDensity_sourceOfMode _ l

private theorem sourceDensity_integrable (s : ℕ) (f : HarmonicLp 1) :
    (∀ l, Integrable (sourceDensity s f l) volume) ∧
      Summable (fun l => ∫ k, ‖sourceDensity s f l k‖) :=
  modeSourceNorm_L1_integrable (fun l => (sourceDensity_measurable s f l).aestronglyMeasurable)
    ((modeSourceNorm_sourceDensity s f).trans_lt enorm_lt_top)

private theorem sourceProduct_sub_left (s : ℕ) (f f' g : HarmonicLp 1) :
    sourceProduct s (f - f') g = sourceProduct s f g - sourceProduct s f' g := by
  apply source_eq_of_density_ae (s := s)
  intro l
  obtain ⟨hfi, hfs⟩ := sourceDensity_integrable s f
  obtain ⟨hfi', hfs'⟩ := sourceDensity_integrable s f'
  obtain ⟨hgi, hgs⟩ := sourceDensity_integrable s g
  have hd := sourceProduct_congr (sourceDensity_sub s f f')
    (fun m => EventuallyEq.rfl (f := sourceDensity s g m))
  filter_upwards [sourceDensity_sourceProduct s (f - f') g l,
    sourceDensity_sub s (sourceProduct s f g) (sourceProduct s f' g) l,
    sourceDensity_sourceProduct s f g l, sourceDensity_sourceProduct s f' g l,
    modeProduct_sub_left_ae hfi hfi' hgi hfs hfs' hgs l] with k h₀ h₁ h₂ h₃ h₄
  rw [h₀, hd, h₁]
  simp only [Pi.sub_apply, h₂, h₃]
  unfold normalizedModeProduct
  rw [show modeProduct (sourceDensity s f - sourceDensity s f') (sourceDensity s g) l k = _ from h₄,
    mul_sub]

private theorem sourceProduct_sub_right (s : ℕ) (f g g' : HarmonicLp 1) :
    sourceProduct s f (g - g') = sourceProduct s f g - sourceProduct s f g' := by
  apply source_eq_of_density_ae (s := s)
  intro l
  obtain ⟨hfi, hfs⟩ := sourceDensity_integrable s f
  obtain ⟨hgi, hgs⟩ := sourceDensity_integrable s g
  obtain ⟨hgi', hgs'⟩ := sourceDensity_integrable s g'
  have hd := sourceProduct_congr (fun m => EventuallyEq.rfl (f := sourceDensity s f m))
    (sourceDensity_sub s g g')
  filter_upwards [sourceDensity_sourceProduct s f (g - g') l,
    sourceDensity_sub s (sourceProduct s f g) (sourceProduct s f g') l,
    sourceDensity_sourceProduct s f g l, sourceDensity_sourceProduct s f g' l,
    modeProduct_sub_right_ae hfi hgi hgi' hfs hgs hgs' l] with k h₀ h₁ h₂ h₃ h₄
  rw [h₀, hd, h₁]
  simp only [Pi.sub_apply, h₂, h₃]
  unfold normalizedModeProduct
  rw [show modeProduct (sourceDensity s f) (sourceDensity s g - sourceDensity s g') l k = _ from h₄,
    mul_sub]

private theorem sourceProductLinear_norm_le (s : ℕ) (f g : HarmonicLp 1) :
    ‖sourceProduct s f g‖ ≤ (normalizedProductConstant s).toReal * ‖f‖ * ‖g‖ := by
  have h := sourceProduct_norm_le s f g
  rw [← enorm_sourceOfMode (p := 1) (f := normalizedModeProduct (sourceDensity s f) (sourceDensity s g))
    (s := s) (h.trans_lt (ENNReal.mul_lt_top (sourceProduct_bound_finite s)
      (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)))] at h
  exact (ENNReal.toReal_mono (ENNReal.mul_lt_top (sourceProduct_bound_finite s)
    (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)).ne h).trans_eq (by
      simp only [ENNReal.toReal_mul, toReal_enorm, mul_assoc])

private def sourceProductLinear (s : ℕ) : HarmonicLp 1 →ₗ[ℂ] HarmonicLp 1 →ₗ[ℂ] HarmonicLp 1 := by
  refine LinearMap.mk₂ ℂ (sourceProduct s) ?_ ?_ ?_ ?_
  · intro f f' g
    have h := sourceProduct_sub_left s (f + f') f' g
    rw [add_sub_cancel_right] at h
    exact sub_eq_iff_eq_add.mp h.symm
  · intro a f g
    apply source_eq_of_density_ae (s := s)
    intro l
    have hd := sourceProduct_congr (sourceDensity_smul s a f)
      (fun m => EventuallyEq.rfl (f := sourceDensity s g m))
    filter_upwards [sourceDensity_sourceProduct s (a • f) g l,
      sourceDensity_smul s a (sourceProduct s f g) l, sourceDensity_sourceProduct s f g l] with k h₀ h₁ h₂
    rw [h₀, hd, normalizedModeProduct_smul_left, h₁]
    simp only [Pi.smul_apply, h₂]
  · intro f g g'
    have h := sourceProduct_sub_right s f (g + g') g'
    rw [add_sub_cancel_right] at h
    exact sub_eq_iff_eq_add.mp h.symm
  · intro a f g
    apply source_eq_of_density_ae (s := s)
    intro l
    have hd := sourceProduct_congr (fun m => EventuallyEq.rfl (f := sourceDensity s f m))
      (sourceDensity_smul s a g)
    filter_upwards [sourceDensity_sourceProduct s f (a • g) l,
      sourceDensity_smul s a (sourceProduct s f g) l, sourceDensity_sourceProduct s f g l] with k h₀ h₁ h₂
    rw [h₀, hd, normalizedModeProduct_smul_right, h₁]
    simp only [Pi.smul_apply, h₂]

/-- Normalized convolution acts as a continuous bilinear map on the
weighted harmonic L¹ space. -/
def sourceProductCLM (s : ℕ) : HarmonicLp 1 →L[ℂ] HarmonicLp 1 →L[ℂ] HarmonicLp 1 :=
  (sourceProductLinear s).mkContinuous₂ _ (sourceProductLinear_norm_le s)

theorem norm_sourceProductCLM_le (s : ℕ) :
    ‖sourceProductCLM s‖ ≤ (normalizedProductConstant s).toReal :=
  LinearMap.mkContinuous₂_norm_le _ ENNReal.toReal_nonneg (sourceProductLinear_norm_le s)

theorem sourceDensity_sourceProductCLM (s : ℕ) (f g : HarmonicLp 1) (l : ℤ) :
    sourceDensity s (sourceProductCLM s f g) l =ᵐ[volume]
      normalizedModeProduct (sourceDensity s f) (sourceDensity s g) l :=
  sourceDensity_sourceProduct s f g l

end QG.Scalar.Geometry.AuxiliaryPrice
