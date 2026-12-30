import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicWeakFlux

/-! Analytic residual substitution on a real phase section. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

theorem evalMode_periodicResidual_of_rateTraces {s : ℕ} (c : Constants) {Q ρ : ℝ}
    {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (h₀f : h₀ < ∞) (w₀f : w₀ < ∞)
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (t : ℝ) (x : Space3)
    {u : ValueIndex → ℝ} {D : DensityRates}
    (hVtrace : ∀ i, evalMode Q (affineCarrierValues s H z i) t x = (u i : ℂ))
    (hRtrace : ∀ i, evalMode Q (affineCarrierRates s W z i) t x = (D.entry i : ℂ)) :
    let V := perturbValues (valueCoordinateMap u)
    (∀ j, evalMode Q (periodicResidualValue c s a H W z j) t x = (valueSource c V D D j : ℂ)) ∧
    (∀ i j, evalMode Q (periodicResidualFlux s a H W z i j) t x = (fluxSource c V D (j,i) : ℂ)) := by
  let δ := periodicValueBall h₀ ρ
  let ν := periodicRateBall w₀ ρ
  have hδ : δ < ∞ := ENNReal.add_lt_top.mpr ⟨h₀f,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hν : ν < ∞ := ENNReal.add_lt_top.mpr ⟨w₀f,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hz' : ‖z‖ₑ ≤ ENNReal.ofReal ρ := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz
  have hV := affineCarrierValues_measurable (s := s) hH z
  have hR := affineCarrierRates_measurable (s := s) hW z
  have hVnorm (i) : modeSourceNorm s 1 (affineCarrierValues s H z i) ≤ δ :=
    (affineCarrierValues_bound z i).trans (add_le_add (hFree i) (mul_le_mul_right hz' _))
  have hRnorm (i) : modeSourceNorm s 1 (affineCarrierRates s W z i) < ∞ :=
    ((affineCarrierRates_bound z i (Or.inl rfl)).trans
      (add_le_add (wFree i) (mul_le_mul_right hz' _))).trans_lt hν
  have hCoeff (i : RateCoefficientIndex) :=
    (ha i).1 _ δ hV hVnorm hδ hEval hTaylor
  have hCoeffMass (i : RateCoefficientIndex) :
      modeSourceNorm s 1 (modeTaylorSeries (a i) (affineCarrierValues s H z)) < ∞ :=
    (hCoeff i).2.1.trans_lt (ENNReal.mul_lt_top hK hδ)
  have hCtrace (i : RateCoefficientIndex) :=
    (hCoeff i).2.2 Q t x u hVtrace
  constructor
  · intro j
    exact evalMode_rateValueModes c a j Q t x u D hV hR (fun i k => hCoeffMass (.inr (j,i,k))) hRnorm
      (fun i k => by simpa only [rateCoefficient, map_zero, perturbValues_zero] using hCtrace (.inr (j,i,k))) hRtrace
  · intro i j
    exact evalMode_rateFluxModes c a (j,i) Q t x u D hV hR (fun m n => hCoeffMass (.inl (m,n))) hRnorm
      (fun m n => by simpa only [rateCoefficient, map_zero, perturbValues_zero, sub_self,
        Complex.ofReal_zero, zero_add] using hCtrace (.inl (m,n))) hRtrace

end QG.Scalar.Geometry.AuxiliaryPrice
