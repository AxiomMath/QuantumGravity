import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedModeSource

/-! Read the exactly opened source, including the original developed ADM
slots, the free zero harmonic and the solved auxiliary increment. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

def restartFreeValueIncrement (c : Constants) (v : CarrierData) (x : Space3) : DensityValues :=
  ⟨Matrix.of fun i j => c.kappa * v.q (tt i j) 0 x, 0, 0⟩

def restartFreeRateIncrement (c : Constants) (v : CarrierData) (x : Space3) : DensityRates :=
  ⟨(fun k i j => c.kappa * partialD (v.q (tt i j) 0) k x),
    Matrix.of (fun i j => c.kappa⁻¹ * v.p (tt i j) 0 x),
    v.p sc 0 x, (fun i => partialD (v.q sc 0) i x), 0, 0⟩

theorem evalMode_changedCarrier_physical {s : ℕ} (hs : 1 ≤ s)
    (c : Constants) {S δ Q : ℝ} {v : CarrierData} (hv : RestartInput S δ v)
    (H₀ : ValueIndex → ModeDensity) (W₀ : RateIndex → ModeDensity)
    (hH : ∀ i l, Measurable (H₀ i l)) (hW : ∀ i l, Measurable (W₀ i l))
    (hHf : ∀ i, modeSourceNorm s 1 (H₀ i) < ∞) (hWf : ∀ i, modeSourceNorm s 1 (W₀ i) < ∞)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (θ : ℝ) (x : Space3) (V₀ : DensityValues) (D₀ : DensityRates)
    (hV₀ : ∀ i, evalMode Q (H₀ i) θ x = (densityValueOffset V₀ i : ℂ))
    (hD₀ : ∀ i, evalMode Q (W₀ i) θ x = (D₀.entry i : ℂ)) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    let V := V₀.shiftBy (restartFreeValueIncrement c v x) 1
    let D := D₀.shiftBy (restartFreeRateIncrement c v x) 1
    (∀ i, evalMode Q (affineCarrierValues s (changedCarrierValues c v H₀) z i) θ x =
      (densityValueOffset (V.shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1) i : ℂ)) ∧
    (∀ i, evalMode Q (affineCarrierRates s (changedCarrierRates c v W₀) z i) θ x =
      ((D.shiftBy (ratesOfJet (auxiliaryJetAt a x)) 1).entry i : ℂ)) := by
  obtain ⟨hV,hD⟩ := RestartInput_freeModes_physical c hv Q θ x
  obtain ⟨hVf,hDf⟩ := RestartInput_freeModes_allWeights c hv s 1
  constructor
  · intro i
    have hm (l : ℤ) : Measurable (changedCarrierValues c v H₀ i l) :=
      (hH i l).add (carrierFreeValues_measurable c v i l)
    have hf := (modeSourceNorm_add_le s le_rfl (H₀ i) (carrierFreeValues c v i)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hHf i,hVf i⟩)
    apply evalMode_affineCarrierValues_physical hs hz θ x i hm hf
    rw [changedCarrierValues, evalMode_add Q θ x (fun l => (hH i l).aestronglyMeasurable)
      (fun l => (carrierFreeValues_measurable c v i l).aestronglyMeasurable) (hHf i) (hVf i),
      hV₀, hV, ← Complex.ofReal_add]
    congr 1
    rcases i with ⟨i,j⟩ | ⟨⟩ | i
    · simp only [densityValueOffset, DensityValues.shiftBy, restartFreeValueIncrement,
        Matrix.add_apply, one_smul, Matrix.of_apply]
      ring
    · simp [densityValueOffset, DensityValues.shiftBy, restartFreeValueIncrement]
    · simp [densityValueOffset, DensityValues.shiftBy, restartFreeValueIncrement]
  · intro i
    have hm (l : ℤ) : Measurable (changedCarrierRates c v W₀ i l) :=
      (hW i l).add (carrierFreeRates_measurable c 0 v i l)
    have hf := (modeSourceNorm_add_le s le_rfl (W₀ i) (carrierFreeRates c 0 v i)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hWf i,hDf i⟩)
    apply evalMode_affineCarrierRates_physical hs hz θ x i hm hf
    rw [changedCarrierRates, evalMode_add Q θ x (fun l => (hW i l).aestronglyMeasurable)
      (fun l => (carrierFreeRates_measurable c 0 v i l).aestronglyMeasurable) (hWf i) (hDf i),
      hD₀, hD, ← Complex.ofReal_add, DensityRates.entry_shiftBy, one_mul]
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl

/-- A weighted developed rate price automatically bounds the ordinary
cylindrical L² norm up to the corresponding order. -/
theorem developedRate_cylindricalPrice {s m : ℕ} (hm : 2 * m ≤ s)
    {W : RateIndex → ModeDensity} {B : ℝ≥0∞}
    (hW : ∀ i l, Measurable (W i l))
    (hB : ∀ i, modeSourceNorm s 2 (W i) ≤ B) (i : RateIndex) :
    eLpNorm (cylinderWeightedMode m (W i)) 2 phaseFrequencyMeasure ≤ B :=
  (cylinderL2_le_modeSourceNorm_two m (hW i)).trans
    ((modeSourceNorm_order_mono hm 2 _).trans (hB i))

end QG.Scalar.Geometry.AuxiliaryPrice
