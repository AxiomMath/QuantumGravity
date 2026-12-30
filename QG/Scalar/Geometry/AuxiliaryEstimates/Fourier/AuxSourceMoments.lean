import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourcePhysicalTranslation

/-! Higher harmonic weights pay all the prescribed translation moments. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem translationFrequencySize_le_weight (l : ℤ) (k : Space3) :
    translationFrequencySize envelopeFrequency l k ≤
      4 * (Real.sqrt (1 + (l : ℝ) ^ 2) * bracket k) := by
  let h := Real.sqrt (1 + (l : ℝ) ^ 2)
  have ha : |(l : ℝ)| ≤ h := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h₁ : 1 ≤ h := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (l : ℝ)])
  have hℓ : |(l : ℝ)| ≤ h * bracket k :=
    ha.trans (le_mul_of_one_le_right (by positivity) (QG.Geometry.one_le_bracket k))
  have hk (i : Axis) : |k i| ≤ h * bracket k := by
    rw [← Real.norm_eq_abs]
    exact (QG.Geometry.coord_le_bracket k i).trans (le_mul_of_one_le_left (QG.Geometry.bracket_pos k).le h₁)
  unfold translationFrequencySize
  rw [Fintype.sum_option]
  simp only [envelopeFrequency]
  refine (add_le_add hℓ (Finset.sum_le_sum fun i _ => hk i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Axis]
  dsimp [h]
  ring

/-- The same measure and exponent can be used for both the higher weight
and the translation moment. The bound does not involve the carrier Q. -/
theorem sourceMoment_envelope_le_higherWeight (s n : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    sourceMoment s p envelopeFrequency f n ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * modeSourceNorm (s + n) p f := by
  unfold sourceMoment modeSourceNorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  have hm : Measurable (translationFrequencySize envelopeFrequency l) :=
    Finset.measurable_sum _ fun i _ => (measurable_envelopeFrequency i l).abs
  have hmeas : AEStronglyMeasurable (fun k => (translationFrequencySize envelopeFrequency l k : ℂ)^n * f l k)
      volume := (((Complex.continuous_ofReal.measurable.comp hm).pow_const n).mul (hf l)).aestronglyMeasurable
  have hscale : ‖(((4 : ℝ) ^ n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ((4 : ℝ) ^ n) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← hscale, ← eLpNorm_const_smul]
  apply eLpNorm_mono (weightedMode_measurable hmeas)
  intro k
  rw [norm_weightedMode, Pi.smul_apply, norm_smul, norm_weightedMode, norm_mul, norm_pow,
    Complex.norm_real, Complex.norm_real]
  have hnon : 0 ≤ translationFrequencySize envelopeFrequency l k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_of_nonneg hnon, Real.norm_of_nonneg (pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) n)]
  calc
    _ ≤ auxModeWeight s l k *
        ((4 * (Real.sqrt (1 + (l : ℝ) ^ 2) * bracket k)) ^ n * ‖f l k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hnon (translationFrequencySize_le_weight l k) n) (norm_nonneg _))
        (auxModeWeight_nonneg s l k)
    _ = _ := by simp only [auxModeWeight, mul_pow, pow_add]; ring

theorem sourceMoment_envelope_lt_top_of_all_weights (s : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h : ∀ n, modeSourceNorm (s + n) p f < ∞) (n : ℕ) :
    sourceMoment s p envelopeFrequency f n < ∞ :=
  (sourceMoment_envelope_le_higherWeight s n p hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h n))

end QG.Scalar.Geometry.AuxiliaryPrice
