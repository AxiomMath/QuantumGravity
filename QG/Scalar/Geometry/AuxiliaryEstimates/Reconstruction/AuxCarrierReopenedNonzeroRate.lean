import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowMultipliers

/-! The nonzero phase harmonics of the reopened velocity gain one inverse
carrier scale when divided by the physical-frequency bracket. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Keep only the nonzero harmonics in the phase coordinate. -/
def carrierNonzeroMode (f : ModeDensity) : ModeDensity := fun l => if l = 0 then 0 else f l

private theorem carrierNonzeroMode_measurable {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) : Measurable (carrierNonzeroMode f l) := by
  by_cases h : l = 0
  · rw [carrierNonzeroMode, ite_eq_left h]
    exact measurable_const
  · simpa only [carrierNonzeroMode, h, ite_false] using hf l

private theorem inverse_shiftedFrequency_bracket_le (Q : ℝ) (hQ : 0 < Q) {l : ℤ}
    (hl : l ≠ 0) (k : Space3) : (ScalarModel.bracket (shiftedFrequency Q l k))⁻¹ ≤ 2 / Q * ScalarModel.bracket k := by
  let ξ := shiftedFrequency Q l k
  let a := ScalarModel.bracket ξ
  let b := ScalarModel.bracket k
  have ha : 0 < a := QG.Geometry.bracket_pos _
  have ha₁ : 1 ≤ a := QG.Geometry.one_le_bracket _
  have hb₁ : 1 ≤ b := QG.Geometry.one_le_bracket _
  have hξ : ‖ξ‖ ≤ a := Real.le_sqrt_of_sq_le (by linarith)
  have hk : ‖k‖ ≤ b := Real.le_sqrt_of_sq_le (by linarith)
  have hAxis : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
  have hShift : ξ - k = (Q * (l : ℝ)) • axis 2 := by simp [ξ, shiftedFrequency]
  have hl₁ : 1 ≤ |(l : ℝ)| := by
    rcases lt_or_gt_of_ne hl with h | h
    · rw [abs_of_nonpos (by exact_mod_cast h.le)]
      exact le_neg_of_le_neg (by exact_mod_cast (show l ≤ -1 by omega))
    · rw [abs_of_nonneg (by exact_mod_cast h.le)]
      exact_mod_cast (show 1 ≤ l by omega)
  have hq : Q ≤ a + b := calc
    Q ≤ Q * |(l : ℝ)| := le_mul_of_one_le_right hQ.le hl₁
    _ = ‖ξ-k‖ := by rw [hShift, norm_smul, hAxis, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hQ]
    _ ≤ ‖ξ‖ + ‖k‖ := norm_sub_le _ _
    _ ≤ a + b := add_le_add hξ hk
  have hqab : Q ≤ 2 * a * b := hq.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hb₁)])
  change a⁻¹ ≤ 2 / Q * b
  rw [div_mul_eq_mul_div, inv_eq_one_div, div_le_div_iff₀ ha hQ]
  linarith

/-- The gain uses the ordinary spatial envelope to cover spatial frequencies
near the carrier cancellation point. It holds for every harmonic except zero. -/
theorem modeSourceNorm_divided_nonzero_le {f : ModeDensity} {Q : ℝ} (hQ : 0 < Q) (s : ℕ) (p : ℝ≥0∞)
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (carrierDividedMode Q (carrierNonzeroMode f)) ≤
      ENNReal.ofReal (2 / Q) * modeSourceNorm (s+1) p f := by
  let d : ℝ := 2 / Q
  have hd : 0 ≤ d := div_nonneg (by norm_num) hQ.le
  rw [show ENNReal.ofReal (2 / Q) = ‖(d : ℂ)‖ₑ from by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hd], ← modeSourceNorm_const_mul]
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable
    (carrierDividedMode_measurable Q (carrierNonzeroMode_measurable hf) l).aestronglyMeasurable) fun k => ?_
  by_cases h : l = 0
  · rw [norm_weightedMode, carrierDividedMode, carrierNonzeroMode, ite_eq_left h]
    simp
  · have hk : 0 ≤ ScalarModel.bracket k := (QG.Geometry.bracket_pos k).le
    have hsqrt : 1 ≤ Real.sqrt (1 + (l : ℝ)^2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (l : ℝ)])
    have hb : ScalarModel.bracket k ≤ auxModeWeight 1 l k := by
      simpa only [auxModeWeight, pow_one] using le_mul_of_one_le_left hk hsqrt
    have hw : auxModeWeight s l k * auxModeWeight 1 l k = auxModeWeight (s+1) l k := by
      simp only [auxModeWeight, pow_succ]
      ring
    have ha : 0 ≤ ScalarModel.bracket (shiftedFrequency Q l k) := (QG.Geometry.bracket_pos _).le
    simp only [norm_weightedMode, carrierDividedMode, carrierNonzeroMode, h, ite_false,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hd]
    calc
      _ ≤ auxModeWeight s l k * ((d * ScalarModel.bracket k) * ‖f l k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (inverse_shiftedFrequency_bracket_le Q hQ h k) (norm_nonneg _)) (auxModeWeight_nonneg s l k)
      _ ≤ auxModeWeight s l k * ((d * auxModeWeight 1 l k) * ‖f l k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hd)
          (norm_nonneg _)) (auxModeWeight_nonneg s l k)
      _ = _ := by rw [← hw]; ring

/-- Apply the nonzero-frequency price to the exact physical Cauchy rate, with
p = 1 and p = 2 and any of the four coordinate rates. -/
theorem CarrierReopenedFourierEntrance.nonzero_divided_rate {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hQ : 0 < Q)
    (j : ReducedRate) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm 19 p (carrierDividedMode Q (carrierNonzeroMode (E.rate j))) ≤ ENNReal.ofReal (2 / Q) * W :=
  (modeSourceNorm_divided_nonzero_le hQ 19 p (E.rate_measurable j)).trans (mul_le_mul_right (E.rate_bound j p hp) _)

/-- Combine the nonzero gain with any supplied estimate on the literal mean.
This is the finite-order receiver for the divided rate. -/
theorem CarrierReopenedFourierEntrance.divided_rate_of_mean {c : Constants} {Q t τ : ℝ} {v : CarrierData}
    {Z : ℝ → Development} {a : ℝ → Aux} {B W L : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W) (hQ : 0 < Q)
    (j : ReducedRate) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
    (hMean : modeSourceNorm 19 p (carrierMeanMode (E.rate j)) ≤ L) :
    modeSourceNorm 19 p (carrierDividedMode Q (E.rate j)) ≤ L + ENNReal.ofReal (2 / Q) * W := by
  have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have he : carrierDividedMode Q (E.rate j) = carrierDividedMode Q (carrierMeanMode (E.rate j)) +
      carrierDividedMode Q (carrierNonzeroMode (E.rate j)) := by
    funext l k
    by_cases h : l = 0 <;> simp [carrierDividedMode, carrierMeanMode, carrierNonzeroMode, h]
  rw [he]
  refine (modeSourceNorm_add_le 19 hp' _ _).trans (add_le_add ?_ (E.nonzero_divided_rate hQ j hp))
  exact (modeSourceNorm_divided_le Q 19 p (carrierMeanMode_measurable (E.rate_measurable j))).trans hMean

end QG.Scalar.Geometry.AuxiliaryPrice
