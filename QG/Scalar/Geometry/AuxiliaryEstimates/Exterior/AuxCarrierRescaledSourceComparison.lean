import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierEnvelopeSobolev
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConfigurationBudget

/-! At a fixed envelope scale, rescaled Sobolev bounds imply the
ordinary Fourier bounds used for cutoff exhaustion. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The conversion to the unscaled norm is uniform in the data, cutoff,
carrier and Fourier exponent. Its only loss is the displayed power of the
fixed envelope scale. -/
theorem eLpNorm_cylinderWeightedMode_le_rescaled {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (m : ℕ) (p : ℝ≥0∞) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (cylinderWeightedMode m f) p phaseFrequencyMeasure ≤
      ENNReal.ofReal ((ε ^ (2 * m))⁻¹) * eLpNorm (cylinderRescaledMode ε m f) p phaseFrequencyMeasure := by
  let C : ℝ := (ε ^ (2*m))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hF : Measurable (cylinderWeightedMode m f) := by
    apply measurable_from_prod_countable_right
    intro l
    exact (show Continuous (fun k : Space3 => (((1 + (l : ℝ)^2 + ‖k‖^2)^m : ℝ) : ℂ)) by fun_prop).measurable.mul (hf l)
  have he : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]
  change _ ≤ ENNReal.ofReal C * _
  rw [← he, ← eLpNorm_const_smul]
  apply eLpNorm_mono hF.aestronglyMeasurable
  intro x
  let X : ℝ := 1 + (x.1 : ℝ)^2 + ‖x.2‖^2
  let Y : ℝ := 1 + (x.1 : ℝ)^2 + ε^2 * ‖x.2‖^2
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hε₂ : ε ^ 2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ hε.le hε₁ 2]
  have hXY : ε^2 * X ≤ Y := by
    unfold X Y
    nlinarith only [hε₂, mul_nonneg (sub_nonneg.mpr hε₂) (sq_nonneg (x.1 : ℝ))]
  have hscale : X^m ≤ C * Y^m := by
    have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg ε) hX) hXY m
    rw [mul_pow, ← pow_mul] at h
    exact (le_inv_mul_iff₀ (pow_pos hε _)).mpr h
  change ‖(↑(X^m) : ℂ) * f x.1 x.2‖ ≤ ‖(C : ℂ) • ((↑(Y^m) : ℂ) * f x.1 x.2)‖
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hC, Real.norm_of_nonneg (pow_nonneg hX _), Real.norm_of_nonneg (pow_nonneg hY _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hscale (norm_nonneg _)

/-- The same rescaled data bound the weighted harmonic source of every
projection, including the L¹ source used for the analytic coefficients. -/
theorem exists_cylinderCutToSource_rescaled_bound : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ s n (v : CylinderL2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (hp : p = 1 ∨ p = 2),
      ‖cylinderCutToSource s n hp v‖ₑ ≤ K * ENNReal.ofReal ((ε ^ (2 * (s+2)))⁻¹) *
        eLpNorm (cylinderRescaledMode ε (s+2) (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K,hK,hb⟩ := exists_cylinderCutToSource_weighted_bound
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ s n v p _ hp
  rw [mul_assoc]
  apply (hb s n v hp).trans
  apply mul_le_mul' le_rfl
  exact eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ _ _
    (f := fun l k => v (l,k))
    (fun l => (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id))

end QG.Scalar.Geometry.AuxiliaryPrice
