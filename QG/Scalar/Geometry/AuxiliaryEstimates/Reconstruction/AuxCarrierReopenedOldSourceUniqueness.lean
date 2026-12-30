import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! Transfer Fourier weights to the original stored sources through their global readouts. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A higher-order offer source pair on the same phasewise first jet gives exactly
the same densities almost everywhere as the original pair of the selected reopening. -/
theorem CarrierOfferFourierReopening.old_source_weights_of_readouts {c : Constants}
    {S Q η κ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t) (hJ : J < (∞ : ℝ≥0∞))
    (s : ℕ) (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hV : ∀ i, modeSourceNorm s 1 (H i) < (∞ : ℝ≥0∞))
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hReadV : ∀ θ x i, evalMode Q (H i) θ x =
      (densityValueOffset (offerDensityValues (Z θ) (t,x)) i : ℂ))
    (hReadW : ∀ θ x i, evalMode Q (W i) θ x =
      ((offerDensityRates c (Z θ) (t,x)).entry i : ℂ)) :
    (∀ i, modeSourceNorm s 1 (A.values i) < (∞ : ℝ≥0∞)) ∧
    (∀ i, modeSourceNorm s 1 (A.rates i) < (∞ : ℝ≥0∞)) ∧
    (∀ i, modeSourceNorm s 2 (A.rates i) < (∞ : ℝ≥0∞)) := by
  have hOldV (i : ValueIndex) : modeSourceNorm 20 1 (A.values i) < (∞ : ℝ≥0∞) :=
    (A.values_bound i).trans_lt (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top)
  have hOldW (i : RateIndex) : modeSourceNorm 20 1 (A.rates i) < (∞ : ℝ≥0∞) :=
    (A.rates_one_bound i).trans_lt (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top)
  have hEqV (i : ValueIndex) := evalMode_injective_ae Q (A.values_measurable i) (hH i)
    (hOldV i) (hV i) fun θ x => (A.values_readout θ x i).trans (hReadV θ x i).symm
  have hEqW (i : RateIndex) := evalMode_injective_ae Q (A.rates_measurable i) (hW i)
    (hOldW i) (hW₁ i) fun θ x => (A.rates_readout θ x i).trans (hReadW θ x i).symm
  exact ⟨fun i => (modeSourceNorm_congr_ae (hEqV i)).trans_lt (hV i),
    fun i => (modeSourceNorm_congr_ae (hEqW i)).trans_lt (hW₁ i),
    fun i => (modeSourceNorm_congr_ae (hEqW i)).trans_lt (hW₂ i)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
