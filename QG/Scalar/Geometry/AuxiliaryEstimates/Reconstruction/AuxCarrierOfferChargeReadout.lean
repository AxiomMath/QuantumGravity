import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Canonical.ProperChange

/-! Identify the charge comparison's unit-lapse density with the prescribed
offer data on any physical slice realizing those data. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Canonical.ProperChange QG.Geometry QG.Scalar.Geometry

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem offerDensity_sliceData (c : Constants) (Z : Development) (t : ℝ)
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (hH : ∀ x, offerDensityValues Z (t,x) = H x)
    (hD : ∀ x, offerDensityRates c Z (t,x) = D x) (hφ : ∀ x, Z.2 (t,x) = φ x) :
    sliceData c Z t =
      ((fun x => (H x).metric), (fun x => (D x).momentum), φ, fun x => (D x).scalarMomentum) := by
  change ((fun x => spatialBlock (Z.1 (t,x))), (fun x => densitized c Z.1 (t,x)),
    (fun x => Z.2 (t,x)), (fun x => scalarPi Z (t,x))) = _
  exact Prod.ext (funext fun x => congrArg DensityValues.metric (hH x)) <|
    Prod.ext (funext fun x => congrArg DensityRates.momentum (hD x)) <|
      Prod.ext (funext hφ) (funext fun x => congrArg DensityRates.scalarMomentum (hD x))

theorem offerDensity_unitLapseReadout (c : Constants) (Z : Development) (t : ℝ)
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (hData : sliceData c Z t =
      ((fun x => (H x).metric), (fun x => (D x).momentum), φ, fun x => (D x).scalarMomentum))
    (hJets : OfferDensitySpatialJets H D φ) (x : Space3) :
    Lab.sliceMetric Z t x = (H x).metric ∧
    densityValues c (sliceFields c (sliceData c Z t)) slicePotentials slicePotentials x =
      noShiftValues (H x) 0 ∧
    densityRates c (sliceFields c (sliceData c Z t)) slicePotentials slicePotentials x =
      noShiftRates (D x) 0 := by
  have hFields : sliceFields c (sliceData c Z t) = fieldsOfOfferDensity c H D φ := by
    rw [hData]
    rfl
  have hMetric : Lab.sliceMetric Z t x = (H x).metric :=
    congrArg (fun A : SliceData => A.1 x) hData
  refine ⟨hMetric, ?_, ?_⟩
  · rw [hFields]
    simp only [densityValues, slicePotentials, fieldsOfOfferDensity_metric, noShiftValues]
    rfl
  · rw [hFields]
    simp only [densityRates, slicePotentials, fieldsOfOfferDensity_metric, fieldsOfOfferDensity_momentum, entryD]
    simp only [fieldsOfOfferDensity, hJets.metric, hJets.scalar, noShiftRates, Pi.zero_apply, partialD_zero]
    rfl

end QG.Scalar.Geometry.AuxiliaryPrice
