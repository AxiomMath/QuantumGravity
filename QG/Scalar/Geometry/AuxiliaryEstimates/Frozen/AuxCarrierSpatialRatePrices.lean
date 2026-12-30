import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-! Actual cutoff rates, ordinary spatial derivatives, and the first
lifted longitudinal derivatives under the same tenth-order cap. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private cutDensity_measurable cutPrice_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem exists_cylinderCutReadout_lowSpatialRatePrices :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
      ∀ (n : ℕ) (v : CylinderL2) {E : ℝ}, 0 ≤ E →
      eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n v (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal E →
      ∀ p : Space3 × ℝ,
        |(cylinderCutReadout n 0 p.2 p.1 v).re| ≤ K * (ε ^ (10 : ℕ))⁻¹ * E ∧
        (∀ i, |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i v)).re| ≤
          K * (ε ^ (10 : ℕ))⁻¹ * E) ∧
        |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 v)).re| ≤
          K * (ε ^ (10 : ℕ))⁻¹ * Q * E := by
  obtain ⟨K₀,hK₀,hOrd⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  obtain ⟨K₁,hK₁,hJet⟩ := exists_evalMode_unscaled_jet_le_of_orderTen
  let K := 2 * max K₀ K₁.toReal
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) (hK₀.trans (le_max_left _ _))
  have h0 : K₀ ≤ max K₀ K₁.toReal := le_max_left _ _
  have h1 : K₁.toReal ≤ max K₀ K₁.toReal := le_max_right _ _
  have h0' : K₀ ≤ K := h0.trans (by dsimp only [K]; linarith [h0])
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ Q hQ n v E hE hCap p
  let f : ModeDensity := fun l k => cylinderCut n v (l,k)
  let M := max K₀ K₁.toReal * (ε ^ (10 : ℕ))⁻¹ * E
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hf := cutDensity_measurable n v
  have hf₁ : modeSourceNorm 1 1 f < (∞ : ℝ≥0∞) := (cutPrice_finite 1 n v).1
  have h := hOrd hε hε₁ hf hE hCap p
  have hNorm : K₀ * (ε ^ (10 : ℕ))⁻¹ * E ≤ K * (ε ^ (10 : ℕ))⁻¹ * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0' (by positivity)) hE
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [cylinderCutReadout_apply]
    exact h.1.trans hNorm
  · rw [cylinderCutReadout_cutDerivative]
    exact (h.2.1 i).trans hNorm
  have hAngle : |realEnvelopeMode (angularModeDerivative f) p| ≤ K₁.toReal * (ε ^ (10 : ℕ))⁻¹ * E := by
    have he : cylinderEnvelopeDifferentiated 1 ![some (0 : Index)] f = angularModeDerivative f := by
      funext l k
      simp [cylinderEnvelopeDifferentiated, cylinderEnvelopeEnergySymbol, cylinderEnvelopeSymbol, angularModeDerivative]
    rw [← he]
    apply abs_realEnvelopeMode_le p (by positivity)
    have hE' := (hJet hε hε₁ hf (by decide : 1 ≤ 6) ![some (0 : Index)] 0 p.2 p.1).trans
      (mul_le_mul' le_rfl hCap)
    rwa [← ENNReal.ofReal_toReal hK₁.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)] at hE'
  rw [cylinderCutReadout_cutDerivative]
  change |(evalMode 0 (phaseModeDerivative Q 2 f) p.2 p.1).re| ≤ _
  rw [evalMode_liftedDerivative_unshifted_eq (f := f) hf hf₁ Q p.2 p.1 2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change |realEnvelopeMode (phaseModeDerivative 0 2 f) p + Q * realEnvelopeMode (angularModeDerivative f) p| ≤ _
  have hS : |realEnvelopeMode (phaseModeDerivative 0 2 f) p| ≤ M :=
    (h.2.1 2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (by positivity)) hE)
  have hA : |realEnvelopeMode (angularModeDerivative f) p| ≤ M :=
    hAngle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hE)
  calc
    _ ≤ |realEnvelopeMode (phaseModeDerivative 0 2 f) p| + Q * |realEnvelopeMode (angularModeDerivative f) p| := by
      simpa only [abs_mul, abs_of_nonneg (zero_le_one.trans hQ)] using
        abs_add_le (realEnvelopeMode (phaseModeDerivative 0 2 f) p) (Q * realEnvelopeMode (angularModeDerivative f) p)
    _ ≤ M + Q * M := add_le_add hS (mul_le_mul_of_nonneg_left hA (zero_le_one.trans hQ))
    _ ≤ Q * M + Q * M := add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ hM) le_rfl
    _ = _ := by dsimp only [K,M]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
