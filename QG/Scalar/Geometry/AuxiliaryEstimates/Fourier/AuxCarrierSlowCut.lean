import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowSobolev

/-! Phase-independent spatial cutoffs preserve the divided carrier price. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

/-- Density of a spatial multiplier which is constant in the envelope angle. -/
def spatialCutMode (χ : Space3 → ℂ) : ModeDensity := fun l => if l = 0 then χ else 0

theorem spatialCutMode_measurable {χ : Space3 → ℂ} (hχ : Measurable χ) (l : ℤ) :
    Measurable (spatialCutMode χ l) := by
  by_cases hl : l = 0
  · simpa only [spatialCutMode, hl, ite_true] using hχ
  · simp only [spatialCutMode, hl, ite_false]
    change Measurable (fun _ : Space3 => (0 : ℂ))
    exact measurable_const

theorem modeProduct_spatialCutMode (χ : Space3 → ℂ) (f : ModeDensity) (l : ℤ) (k : Space3) :
    modeProduct (spatialCutMode χ) f l k = ∫ x, χ x * f l (k - x) := by
  rw [modeProduct, tsum_eq_single 0]
  · simp [modePair, convolution, spatialCutMode]
  · intro i hi
    simp [modePair, convolution, spatialCutMode, hi]

private theorem bracket_shifted_sub_le (Q : ℝ) (l : ℤ) (k x : Space3) :
    ScalarModel.bracket (shiftedFrequency Q l (k - x)) ≤
      3 * (ScalarModel.bracket (shiftedFrequency Q l k) * ScalarModel.bracket x) := by
  let a := shiftedFrequency Q l k
  have hEq : shiftedFrequency Q l (k - x) = a - x := by dsimp [shiftedFrequency, a]; abel
  have h₁ : ‖a‖ ≤ ScalarModel.bracket a := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ : ‖x‖ ≤ ScalarModel.bracket x := Real.le_sqrt_of_sq_le (by linarith)
  have h₃ : ScalarModel.bracket (a - x) ≤ 1 + ‖a - x‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg (a - x)]⟩
  have hn : ‖a - x‖ ≤ ‖a‖ + ‖x‖ := norm_sub_le _ _
  have hA : 1 ≤ ScalarModel.bracket a := QG.Geometry.one_le_bracket a
  have hX : 1 ≤ ScalarModel.bracket x := QG.Geometry.one_le_bracket x
  rw [hEq]
  change ScalarModel.bracket (a - x) ≤ 3 * (ScalarModel.bracket a * ScalarModel.bracket x)
  nlinarith only [h₁, h₂, h₃, hn, hA, hX,
    mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hX)]

private theorem dividedCut_pointwise (s : ℕ) (Q : ℝ) (χ : Space3 → ℂ) (f : ModeDensity)
    (l : ℤ) (k : Space3) :
    ‖weightedMode s (carrierDividedMode Q (modeProduct (spatialCutMode χ) f)) l k‖ₑ ≤
      ENNReal.ofReal (3 * (2 : ℝ)^s) *
        ((fun x => ‖weightedMode (s+1) (spatialCutMode χ) 0 x‖ₑ) ⋆ₗ
          (fun x => ‖weightedMode s (carrierDividedMode Q f) l x‖ₑ)) k := by
  let A := ScalarModel.bracket (shiftedFrequency Q l k)
  have hA : 0 < A := QG.Geometry.bracket_pos _
  change ‖(auxModeWeight s l k : ℂ) * ((A : ℂ)⁻¹ * modeProduct (spatialCutMode χ) f l k)‖ₑ ≤ _
  rw [modeProduct_spatialCutMode, ← mul_assoc, ← integral_const_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp only [lconvolution_def, neg_add_eq_sub]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let B := ScalarModel.bracket (shiftedFrequency Q l (k - x))
  have hB : 0 < B := QG.Geometry.bracket_pos _
  have hw : auxModeWeight s l k ≤ (2 : ℝ)^s *
      (auxModeWeight s 0 x * auxModeWeight s l (k-x)) := by
    have he : x + (k - x) = k := by abel
    simpa only [zero_add, he] using auxModeWeight_add_le s 0 l x (k-x)
  have hX : 0 ≤ ScalarModel.bracket x := (QG.Geometry.bracket_pos _).le
  have hF : auxModeWeight (s+1) 0 x = auxModeWeight s 0 x * ScalarModel.bracket x := by
    simp [auxModeWeight, pow_succ]
  have hShift : B ≤ 3 * (A * ScalarModel.bracket x) := bracket_shifted_sub_le Q l k x
  have hRatio : A⁻¹ ≤ 3 * ScalarModel.bracket x * B⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hB).mpr
    rw [inv_mul_eq_div, div_le_iff₀ hA]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hShift
  change ‖((auxModeWeight s l k : ℂ) * (A : ℂ)⁻¹) * (χ x * f l (k-x))‖ₑ ≤
    ENNReal.ofReal (3 * (2 : ℝ)^s) *
      (‖(auxModeWeight (s+1) 0 x : ℂ) * χ x‖ₑ *
        ‖(auxModeWeight s l (k-x) : ℂ) * ((B : ℂ)⁻¹ * f l (k-x))‖ₑ)
  rw [← ofReal_norm, ← ofReal_norm ((auxModeWeight (s+1) 0 x : ℂ) * χ x),
    ← ofReal_norm ((auxModeWeight s l (k-x) : ℂ) * ((B : ℂ)⁻¹ * f l (k-x))),
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (auxModeWeight_nonneg _ _ _),
    Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hB.le, hF, Real.norm_of_nonneg hX]
  calc
    _ ≤ (((2 : ℝ)^s * (auxModeWeight s 0 x * auxModeWeight s l (k-x))) *
        (3 * ScalarModel.bracket x * B⁻¹)) * (‖χ x‖ * ‖f l (k-x)‖) := by
      gcongr
      positivity [auxModeWeight_nonneg s 0 x, auxModeWeight_nonneg s l (k-x)]
    _ = _ := by ring

private theorem dividedCut_eLpNorm {s : ℕ} {p : ℝ≥0∞} (Q : ℝ) {χ : Space3 → ℂ} {f : ModeDensity}
    (hχ : Measurable χ) (hf : ∀ l, Measurable (f l))
    (hYoung : ∀ {F G : Space3 → ℝ≥0∞}, Measurable F → Measurable G →
      eLpNorm (F ⋆ₗ G) p volume ≤ eLpNorm F 1 volume * eLpNorm G p volume)
    (l : ℤ) : eLpNorm (weightedMode s (carrierDividedMode Q (modeProduct (spatialCutMode χ) f)) l) p volume ≤
      ENNReal.ofReal (3 * (2 : ℝ)^s) *
        (eLpNorm (weightedMode (s+1) (spatialCutMode χ) 0) 1 volume *
          eLpNorm (weightedMode s (carrierDividedMode Q f) l) p volume) := by
  let a := weightedMode (s+1) (spatialCutMode χ) 0
  let b := weightedMode s (carrierDividedMode Q f) l
  have ham : Measurable a := (Complex.continuous_ofReal.comp (continuous_auxModeWeight (s+1) 0)).measurable.mul
    (spatialCutMode_measurable hχ 0)
  have hbm : Measurable b := (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.mul
    (carrierDividedMode_measurable Q hf l)
  have ha := ham.aestronglyMeasurable (μ := volume)
  have hb := hbm.aestronglyMeasurable (μ := volume)
  have hW := weightedMode_measurable (s := s) (carrierDividedMode_measurable Q
    (modeProduct_measurable (spatialCutMode_measurable hχ) hf) l).aestronglyMeasurable
  let F := (fun x => ‖a x‖ₑ) ⋆ₗ (fun x => ‖b x‖ₑ)
  have hBound : ∀ᵐ k ∂volume,
      ‖weightedMode s (carrierDividedMode Q (modeProduct (spatialCutMode χ) f)) l k‖ₑ ≤
        ENNReal.ofReal (3 * (2 : ℝ)^s) * ‖F k‖ₑ :=
    Eventually.of_forall fun k => by simpa only [enorm_eq_self] using dividedCut_pointwise s Q χ f l k
  have hNorm : eLpNorm F p volume ≤ eLpNorm a 1 volume * eLpNorm b p volume := by
    simpa only [F, eLpNorm_enorm _ ha, eLpNorm_enorm _ hb] using hYoung ham.enorm hbm.enorm
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hW hBound).trans (mul_le_mul_right hNorm _)

/-- A spatial cutoff spends one unshifted moment of its Fourier kernel to
preserve the divided velocity norm. The constant is independent of the
carrier frequency and of the occupied Fourier harmonics. -/
theorem carrierDividedMode_spatialCut (s : ℕ) (Q : ℝ) {χ : Space3 → ℂ} {f : ModeDensity}
    (hχ : Measurable χ) (hf : ∀ l, Measurable (f l)) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (carrierDividedMode Q (normalizedModeProduct (spatialCutMode χ) f)) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (3 * (2 : ℝ)^s)) *
        (eLpNorm (weightedMode (s+1) (spatialCutMode χ) 0) 1 volume *
          modeSourceNorm s p (carrierDividedMode Q f)) := by
  have hYoung {F G : Space3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
      eLpNorm (F ⋆ₗ G) p volume ≤ eLpNorm F 1 volume * eLpNorm G p volume := by
    rcases hp with rfl | rfl
    · exact (spatialConv_L1 hF hG).le
    · exact spatialConv_L2 hF hG
  have hEq : carrierDividedMode Q (normalizedModeProduct (spatialCutMode χ) f) =
      fun l k => (auxFourierNormalization : ℂ) * carrierDividedMode Q (modeProduct (spatialCutMode χ) f) l k := by
    funext l k
    simp only [normalizedModeProduct, carrierDividedMode]
    ring
  rw [hEq, modeSourceNorm_const_mul]
  have hBound := ENNReal.tsum_le_tsum (dividedCut_eLpNorm (s := s) Q hχ hf hYoung)
  simpa only [modeSourceNorm, ENNReal.tsum_mul_left, mul_assoc] using
    mul_le_mul_right hBound ‖(auxFourierNormalization : ℂ)‖ₑ

end QG.Scalar.Geometry.AuxiliaryPrice
