import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseBudget

/-! Absolute Fourier flux estimates on the periodic contraction ball. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

theorem periodicResidualFlux_ball_mass {s : ℕ} (c : Constants) {Q ρ : ℝ}
    {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (h₀f : h₀ < ∞) (w₀f : w₀ < ∞)
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀)
    (wFree₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) :
    let F := periodicResidualFlux s a H W z
    (∀ i j l, Measurable (F i j l)) ∧ modeSourceNorm s 1 (fluxSourceMass F) < ∞ := by
  let v := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  have hv : v < ∞ := ENNReal.add_lt_top.mpr ⟨h₀f,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hw : w < ∞ := ENNReal.add_lt_top.mpr ⟨w₀f,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hz' : ‖z‖ₑ ≤ ENNReal.ofReal ρ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz
  have hV := affineCarrierValues_measurable (s := s) hH z
  have hR := affineCarrierRates_measurable (s := s) hW z
  have hVnorm (i) : modeSourceNorm s 1 (affineCarrierValues s H z i) ≤ v :=
    (affineCarrierValues_bound z i).trans (add_le_add (hFree i) (mul_le_mul_right hz' _))
  have hRnorm {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hWn : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i) :
      modeSourceNorm s p (affineCarrierRates s W z i) ≤ w :=
    (affineCarrierRates_bound z i hp).trans (add_le_add (hWn i) (mul_le_mul_right hz' _))
  have hB := rateResidualBudgets c ha hV hR hVnorm hv hEval hTaylor
    (hRnorm (Or.inl rfl) wFree₁) (hRnorm (Or.inr rfl) wFree₂)
  exact ⟨fun i j => rateFluxModes_measurable a hV hR (j,i),
    hB.2.2.2.1.trans_lt
      (ENNReal.mul_lt_top (fluxResidualConstant_lt_top s) (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top hK hv) hw))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
