import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity
import QG.Scalar.Geometry.Dirichlet.SmoothPoint

/-! Fourier prices for the same initial carrier and for finite-order
developed data. The initial value needs only its weighted L¹ density. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

/-- The canonical initial rate density of any graph at order at most 45
has the ordinary cylindrical L² weight at every even order up to the graph order.
The graph density here is lifted at its original weight. -/
theorem initialCarrier_affineRate_cylinderL2 {s m : ℕ} (hms : 2 * m ≤ s) (hs : s ≤ 45)
    (c : Constants) {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u)
    (z : AuxiliaryModeGraph Q) (i : RateIndex) :
    MemLp (cylinderWeightedMode m (affineCarrierRates s (carrierFreeRates c Q u) z i))
      2 phaseFrequencyMeasure := by
  have hm := affineCarrierRates_measurable (s := s) (carrierFreeRates_measurable c Q u) z i
  have h := affineCarrierRates_bound (s := s) (W := carrierFreeRates c Q u) z i
    (Or.inr rfl)
  have hfree := (CarrierInput_freeBudgets hs c hu).2.2 i
  have hfin : modeSourceNorm s 2 (carrierFreeRates c Q u i) + affineRateConstant * ‖z‖ₑ <
      (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr
    ⟨hfree.trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top),
      ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩
  exact cylinderL2_of_modeSourceNorm_two m hm
    ((modeSourceNorm_order_mono hms 2 _).trans_lt (h.trans_lt hfin))

/-- On the priced order-45 graph, the actual initial value traces retain
their order-45 L¹ price and the actual canonical rate traces have the
order-44 cylindrical L² weight. -/
theorem initialCarrier_affineSource_order45 (c : Constants) {S Q B : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) (z : AuxiliaryModeGraph Q) :
    (∀ i, modeSourceNorm 45 1 (affineCarrierValues 45 (carrierFreeValues c u) z i) <
      (∞ : ℝ≥0∞)) ∧
    (∀ i, MemLp (cylinderWeightedMode 22 (affineCarrierRates 45 (carrierFreeRates c Q u) z i))
      2 phaseFrequencyMeasure) := by
  refine ⟨fun i => ?_, initialCarrier_affineRate_cylinderL2 (by decide) (by decide) c hu z⟩
  have h := (affineCarrierValues_bound (s := 45) (H := carrierFreeValues c u) z i)
  have hfree := (CarrierInput_freeBudgets (s := 45) le_rfl c hu).1 i
  exact h.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hfree.trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top),
      ENNReal.mul_lt_top affineValueConstant_lt_top enorm_lt_top⟩)

/-- Identify the input densities used by the cylindrical estimates with
the initial physical values and rates at every phase. -/
theorem evalMode_initialCarrier_affineSource {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (t : ℝ) {y : Amp} (hy : SmoothEnergy y)
    (hread : ∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i))
    (x : Space3) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    (∀ i, evalMode Q (affineCarrierValues s (carrierFreeValues c u) z i) t x =
      (densityValueOffset (baseDensityValues c y a x) i : ℂ)) ∧
    (∀ i, evalMode Q (affineCarrierRates s (carrierFreeRates c Q u) z i) t x =
      ((baseDensityRates c y a x).entry i : ℂ)) := by
  let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
  have ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f := by
    intro f hf
    obtain ⟨j, rfl⟩ := mem_auxFields_iff.mp hf
    exact (reconstructedAux_graph_slot_contDiff_order (s := s) Q t z j).of_le
      (by exact_mod_cast hs₁)
  have haux : baseDensityValues c y a x =
      (baseDensityValues c y 0 x).shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1 := by
    simpa only [baseDensityValues, valuesOfJet_at, one_smul, zero_add] using
      densityValues_affine c (Energy.data y) 0 a 1 x
  obtain ⟨hV, hR, _⟩ := CarrierInput_freeBudgets hs c hu
  have htr := evalMode_carrierFree_physical hs c hu t x hread
  constructor
  · intro i
    rw [haux]
    exact evalMode_affineCarrierValues_physical hs₁ hz t x i (carrierFreeValues_measurable c u i)
      ((hV i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top))
      (htr.1 i)
  · intro i
    rw [baseDensityRates_add_aux hy ha]
    exact evalMode_affineCarrierRates_physical hs₁ hz t x i (carrierFreeRates_measurable c Q u i)
      ((hR i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top))
      (htr.2 i)

/-- Finite-order developed data pay exactly the source moments accessible
through the higher-order cylindrical bound in the Fourier budget. -/
theorem developedSource_moment_finite_of_cylinderL2 (s n : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l))
    (h : MemLp (cylinderWeightedMode (s + n + 2) f) 2 phaseFrequencyMeasure) :
    sourceMoment s 1 envelopeFrequency f n < (∞ : ℝ≥0∞) ∧ sourceMoment s 2 envelopeFrequency f n < (∞ : ℝ≥0∞) := by
  have hprice := developedSource_prices_finite_of_cylinderL2 (s + n) hf h
  exact ⟨(sourceMoment_envelope_le_higherWeight s n 1 hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprice.1),
    (sourceMoment_envelope_le_higherWeight s n 2 hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprice.2)⟩

/-- A developed value moment of order n uses the old L¹ price at s+n
and the cylindrical L² norm of the increment at order 2(s+n+2). -/
theorem developedValue_moment_finite_of_cylinderL2 (s n : ℕ) {a w : ModeDensity}
    (ha : ∀ l, Measurable (a l)) (hw : ∀ l, Measurable (w l))
    (hA : modeSourceNorm (s + n) 1 a < (∞ : ℝ≥0∞))
    (hW : MemLp (cylinderWeightedMode (s + n + 2) w) 2 phaseFrequencyMeasure) :
    sourceMoment s 1 envelopeFrequency (a + w) n < (∞ : ℝ≥0∞) := by
  refine (sourceMoment_envelope_le_higherWeight s n 1 (fun l => (ha l).add (hw l))).trans_lt ?_
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact (modeSourceNorm_add_le (s + n) le_rfl a w).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hA, (developedSource_prices_finite_of_cylinderL2 (s + n) hw hW).1⟩)

/-- Keep an initial value density in L¹ and apply the quantitative
cylindrical Fourier loss only to the developed increment. The same
constant controls both prices for the increment itself. -/
theorem exists_developedSource_price_with_initial_value :
    ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧ ∀ (s : ℕ) (a w : ModeDensity),
      (∀ l, Measurable (w l)) →
      let B := eLpNorm (cylinderWeightedMode (s + 2) w) 2 phaseFrequencyMeasure
      modeSourceNorm s 1 (a + w) ≤ modeSourceNorm s 1 a + K * B ∧
      max (modeSourceNorm s 1 w) (modeSourceNorm s 2 w) ≤ K * B := by
  obtain ⟨K, hK, h⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K, hK, fun s a w hw => ?_⟩
  have hprice := h s hw
  exact ⟨(modeSourceNorm_add_le s le_rfl a w).trans
    (add_le_add_right ((le_max_left _ _).trans hprice) _), hprice⟩

end QG.Scalar.Geometry.AuxiliaryPrice
