import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightWholeSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedLocalization

/-! All-order ordinary weighted moments after localizing the changed Cauchy data. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeSourceNorm_phaseModeDerivative_two_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension

/-- At a fixed carrier frequency, weighted L¹ of each global changed
configuration and time-rate density gives all ordinary cylindrical L²
orders after the actual entrance bump. The lifted spatial rows use the
localized configuration with one additional Fourier weight. -/
theorem CarrierReopenedFourierEntrance.localizedWeightedMoments_of_modeSourceNorm_one
    {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development}
    {a : ℝ → Aux} {V W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a V W)
    (hConfig : ∀ j m, modeSourceNorm m 1 (E.config j) < ∞)
    (hTime : ∀ j m, modeSourceNorm m 1 (E.rate (0,j)) < ∞)
    {o : Space3} (b : ContDiffBump o) : CarrierReopenedLocalizedWeightedMoments E b := by
  let χ := carrierBumpFourier b
  have hχ : Measurable χ := (carrierBumpFourier b).continuous.measurable
  have hBump (m : ℕ) : modeSourceNorm m 2 (spatialCutMode χ) < ∞ := by
    rw [spatialCutMode_norm]
    exact (carrierBumpFourier_weighted_memLp b m 2).eLpNorm_lt_top
  have hLocal {f : ModeDensity} {m : ℕ}
      (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm m 1 f < ∞) :
      modeSourceNorm m 2 (localCarrierMode χ f) < ∞ :=
    (localCarrierMode_L1_left (Or.inr rfl) hχ hf).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top h (hBump m)))
  have hValue (j : ReducedComponent) (m : ℕ) :=
    hLocal (E.config_measurable j) (hConfig j m)
  have hValueMeas (j : ReducedComponent) :=
    localCarrierMode_measurable hχ (E.config_measurable j)
  refine ⟨fun j m => cylinderL2_of_modeSourceNorm_two m (hValueMeas j) (hValue j (2*m)),?_⟩
  rintro ⟨i,j⟩ m
  induction i using Fin.cases with
  | zero =>
    exact cylinderL2_of_modeSourceNorm_two m
      (localCarrierMode_measurable hχ (E.rate_measurable (0,j)))
      (hLocal (E.rate_measurable (0,j)) (hTime j (2*m)))
  | succ i =>
    refine cylinderL2_of_modeSourceNorm_two m (phaseModeDerivative_measurable Q i (hValueMeas j)) ?_
    exact (modeSourceNorm_phaseModeDerivative_two_le Q i (2*m) (hValueMeas j)).trans_lt
      (ENNReal.mul_lt_top enorm_lt_top (hValue j (2*m+1)))

end QG.Scalar.Geometry.AuxiliaryPrice
