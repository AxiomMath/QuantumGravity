import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity

/-! Fourier multipliers for the quadratic entrance rates of a hard carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

/-- Divide by the bracket at the physical, shifted frequency. -/
def carrierDividedMode (Q : ℝ) (f : ModeDensity) : ModeDensity :=
  fun l k => (↑(ScalarModel.bracket (shiftedFrequency Q l k)) : ℂ)⁻¹ * f l k

/-- Keep only the mean in the periodic envelope coordinate. -/
def carrierMeanMode (f : ModeDensity) : ModeDensity := fun l => if l = 0 then f l else 0

theorem carrierDividedMode_measurable (Q : ℝ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) : Measurable (carrierDividedMode Q f l) := by
  have hc : Continuous (fun k : Space3 => (ScalarModel.bracket (shiftedFrequency Q l k) : ℂ)) := by
    unfold ScalarModel.bracket shiftedFrequency
    fun_prop
  exact hc.measurable.inv.mul (hf l)

theorem carrierMeanMode_measurable {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) : Measurable (carrierMeanMode f l) := by
  by_cases hl : l = 0
  · simpa only [carrierMeanMode, hl, ite_true] using hf l
  · simp only [carrierMeanMode, hl, ite_false]
    exact measurable_const

private theorem modeSourceNorm_of_norm_le {s : ℕ} {p : ℝ≥0∞} {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hle : ∀ l k, ‖f l k‖ ≤ ‖g l k‖) :
    modeSourceNorm s p f ≤ modeSourceNorm s p g := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable (hf l).aestronglyMeasurable) fun k => ?_
  simp only [norm_weightedMode]
  exact mul_le_mul_of_nonneg_left (hle l k) (auxModeWeight_nonneg s l k)

theorem modeSourceNorm_divided_le (Q : ℝ) (s : ℕ) (p : ℝ≥0∞) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (carrierDividedMode Q f) ≤ modeSourceNorm s p f := by
  apply modeSourceNorm_of_norm_le (carrierDividedMode_measurable Q hf)
  intro l k
  have hbr := QG.Geometry.bracket_pos (shiftedFrequency Q l k)
  simp only [carrierDividedMode, norm_mul, norm_inv, Complex.norm_real]
  rw [Real.norm_of_nonneg (show 0 ≤ ScalarModel.bracket (shiftedFrequency Q l k) from hbr.le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (QG.Geometry.one_le_bracket _))

theorem modeSourceNorm_mean_le (s : ℕ) (p : ℝ≥0∞) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (carrierMeanMode f) ≤ modeSourceNorm s p f := by
  apply modeSourceNorm_of_norm_le (carrierMeanMode_measurable hf)
  intro l k
  by_cases hl : l = 0
  · simp [carrierMeanMode, hl]
  · simp [carrierMeanMode, hl]

theorem modeSourceNorm_divided_derivative_le (Q : ℝ) (i : Axis) (s : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (carrierDividedMode Q (phaseModeDerivative Q i f)) ≤
      modeSourceNorm s p f := by
  apply modeSourceNorm_of_norm_le (carrierDividedMode_measurable Q (phaseModeDerivative_measurable Q i hf))
  intro l k
  have hbr := QG.Geometry.bracket_pos (shiftedFrequency Q l k)
  simp only [carrierDividedMode, phaseModeDerivative, norm_mul, norm_inv, Complex.norm_real,
    ← mul_assoc]
  rw [Real.norm_of_nonneg (show 0 ≤ ScalarModel.bracket (shiftedFrequency Q l k) from hbr.le)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← div_eq_inv_mul]
  exact (div_le_one (show 0 < ScalarModel.bracket (shiftedFrequency Q l k) from hbr)).2
    ((norm_auxModeMultiplier_le Q i l k).trans (Real.le_sqrt_of_sq_le (by linarith)))

theorem modeSourceNorm_mean_derivative_le (Q : ℝ) (i : Axis) (s : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (carrierMeanMode (phaseModeDerivative Q i f)) ≤
      modeSourceNorm (s+1) p f := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable
    (carrierMeanMode_measurable (phaseModeDerivative_measurable Q i hf) l).aestronglyMeasurable) fun k => ?_
  by_cases hl : l = 0
  · subst l
    have hQ : auxModeMultiplier Q i 0 k = auxModeMultiplier 0 i 0 k := by simp [auxModeMultiplier]
    simp only [norm_weightedMode, carrierMeanMode, ite_true, phaseModeDerivative, norm_mul, hQ]
    have h := (norm_auxModeMultiplier_le 0 i 0 k).trans (phaseFrequency_norm_le 0 (0,k))
    have h' : ‖auxModeMultiplier 0 i 0 k‖ ≤ auxModeWeight 1 0 k := by simpa using h
    calc
      _ ≤ auxModeWeight s 0 k * (auxModeWeight 1 0 k * ‖f 0 k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
          (auxModeWeight_nonneg _ _ _)
      _ = _ := by simp only [auxModeWeight, pow_succ]; ring
  · simp only [norm_weightedMode, carrierMeanMode, hl, ite_false, Pi.zero_apply, norm_zero, mul_zero]
    positivity [auxModeWeight_nonneg (s+1) l k]

theorem modeSourceNorm_divided_harmonic_le (Q : ℝ) (s : ℕ) (f : Periodic)
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (carrierDividedMode Q (harmonic f)) ≤ aNorm s f Q true := by
  apply ENNReal.tsum_le_tsum
  intro l
  have hterm : weightedMode s (carrierDividedMode Q (harmonic f)) l =
      fun k => ((auxModeWeight s l k / ScalarModel.bracket (shiftedFrequency Q l k) : ℝ) : ℂ) * harmonic f l k := by
    funext k
    simp [weightedMode, carrierDividedMode, div_eq_mul_inv, mul_assoc]
  rw [hterm]
  change eLpNorm _ p volume ≤ eLpNorm _ 1 volume + eLpNorm _ 2 volume
  rcases hp with rfl | rfl
  · exact le_add_of_nonneg_right bot_le
  · exact le_add_of_nonneg_left bot_le

theorem modeSourceNorm_mean_harmonic_le (s : ℕ) (f : Periodic) {p : ℝ≥0∞}
    (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (carrierMeanMode (harmonic f)) ≤ aNorm s f 0 false true := by
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hl : l = 0
  · subst l
    simp only [ne_self_iff_false, and_false, ite_false, Bool.false_eq_true, div_one]
    let F := weightedMode s (harmonic f) 0
    change eLpNorm F p volume ≤ eLpNorm F 1 volume + eLpNorm F 2 volume
    rcases hp with rfl | rfl
    · exact le_add_of_nonneg_right bot_le
    · exact le_add_of_nonneg_left bot_le
  · have he : weightedMode s (carrierMeanMode (harmonic f)) l = 0 := by
      funext k
      simp [weightedMode, carrierMeanMode, hl]
    rw [he, eLpNorm_zero]
    exact bot_le

end QG.Scalar.Geometry.AuxiliaryPrice
