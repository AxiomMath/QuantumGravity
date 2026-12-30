import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedHarmonicEntrance
import QG.Canonical.ProperChange

/-! Transfer the prescribed changed first jet and its constraints to
the actual second development. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry ProperChange

/-- Any solution with the prescribed first jet has the same values and
rates as the affine entrance, even if the two time origins differ. -/
theorem HasDensityCauchyJet.of_matchingJet {c : Constants} {H D φ τ T Z F}
    (hZ : HasDensityCauchyJet c H D φ τ Z)
    (hF : ∀ x, CarrierCauchyJetEq F Z (T,x) (τ,x)) :
    HasDensityCauchyJet c H D φ T F :=
  ⟨fun x => (hF x).1.trans (hZ.metric x), fun x => (hF x).2.1.trans (hZ.scalar x),
    fun x k => ((hF x).2.2.1 k).trans (hZ.metricRate x k),
    fun x k => ((hF x).2.2.2 k).trans (hZ.scalarRate x k)⟩

/-- Physical profiles used by the reduced configuration and rate slots. -/
theorem HasDensityCauchyJet.reduced_readouts {c : Constants} {H D φ τ Z}
    (hZ : HasDensityCauchyJet c H D φ τ Z) (x : Space3) :
    (∀ j : ReducedComponent, carrierField Z j (τ,x) = j.elim
      (fun ij => densityCauchyMetric (H x) ij.1 ij.2 - flat4 ij.1 ij.2) (fun _ => φ x)) ∧
    ∀ k : ReducedRate, d4 (carrierField Z k.2) k.1 (τ,x) = k.2.elim
      (fun ij => densityCauchyMetricJet c (H x) (D x) k.1 ij.1 ij.2)
      (fun _ => densityCauchyScalarJet (H x) (D x) k.1) := by
  constructor
  · rintro (ij | j)
    · simp only [carrierField, Sum.elim_inl, hZ.metric]
    · exact hZ.scalar x
  · rintro ⟨k, ij | j⟩
    · have he := congrArg (fun g : Tensor => g ij.1 ij.2) (hZ.metricRate x k)
      simpa only [carrierField, Sum.elim_inl, d4, fderiv_sub_const, Gauge.matrixD_apply] using he
    · exact hZ.scalarRate x k

/-- The canonical four-slot spatial slice after reopening. -/
def reopenedOfferSliceData (c : Constants) (v : CarrierData) (Z : Development) (t : ℝ)
    (a : Aux) : SliceData :=
  ((fun x => (reopenedOfferValues c v Z t a x).metric),
    (fun x => (reopenedOfferRates c v Z t a x).momentum),
    reopenedOfferScalar v Z t, fun x => (reopenedOfferRates c v Z t a x).scalarMomentum)

/-- The changed constraints concern exactly the physical slice of a
realization, whichever entrance date the realization uses. -/
theorem HasReopenedOfferJet.sliceData {c : Constants} {v : CarrierData}
    {Z F : Development} {t τ : ℝ} {a : Aux}
    (hF : HasReopenedOfferJet c v Z t a τ F)
    (hg : ∀ x i j, ContDiffAt ℝ 1 (fun p => F.1 p i j) (τ,x))
    (hRates : DensityCauchySpatialRates (reopenedOfferValues c v Z t a)
      (reopenedOfferRates c v Z t a) (reopenedOfferScalar v Z t))
    (hm : ∀ x, (reopenedOfferValues c v Z t a x).metric.PosDef ∧
      0 < 1 + (reopenedOfferValues c v Z t a x).lapseCorrection) :
    sliceData c F τ = reopenedOfferSliceData c v Z t a := by
  have h x := hF.offerDensity hg hRates hm x
  change ((fun x => spatialBlock (F.1 (τ,x))), (fun x => densitized c F.1 (τ,x)),
    (fun x => F.2 (τ,x)), (fun x => scalarPi F (τ,x))) = _
  exact Prod.ext (funext fun x => congrArg DensityValues.metric (h x).1) <|
    Prod.ext (funext fun x => congrArg DensityRates.momentum (h x).2) <|
      Prod.ext (funext hF.scalar) (funext fun x => congrArg DensityRates.scalarMomentum (h x).2)

/-- On the physical date, read the changed constraint certificate on the
realized second slice and the two gauge certificates on its development. -/
theorem HasReopenedOfferJet.constrained_reopened {c : Constants} {v : CarrierData}
    {Z F : Development} {t : ℝ} {a : Aux}
    (hF : HasReopenedOfferJet c v Z t a t F)
    (hg : ∀ x i j, ContDiffAt ℝ 1 (fun p => F.1 p i j) (t,x))
    (hRates : DensityCauchySpatialRates (reopenedOfferValues c v Z t a)
      (reopenedOfferRates c v Z t a) (reopenedOfferScalar v Z t))
    (hm : ∀ x, (reopenedOfferValues c v Z t a x).metric.PosDef ∧
      0 < 1 + (reopenedOfferValues c v Z t a x).lapseCorrection)
    (hConstraints : SliceConstrained c (reopenedOfferSliceData c v Z t a))
    (hGauge : ∀ x, gaugeData c F.1 (t,x) = gaugeData c Z.1 (t,x))
    (hGaugeTime : ∀ x, deriv (fun u => gaugeData c F.1 (u,x)) t =
      deriv (fun u => gaugeData c Z.1 (u,x)) t) :
    (sliceFields c (ProperChange.sliceData c F t)).AdmEquations c slicePotentials ∧ Reopened c v Z F t a := by
  have h x := hF.offerDensity hg hRates hm x
  refine ⟨?_, reopened_of_offerDensity c v Z F t a hF.scalar
    (fun x => (h x).1) (fun x => (h x).2) hGauge hGaugeTime⟩
  rw [hF.sliceData hg hRates hm]
  exact hConstraints

end QG.Scalar.Geometry.AuxiliaryPrice
