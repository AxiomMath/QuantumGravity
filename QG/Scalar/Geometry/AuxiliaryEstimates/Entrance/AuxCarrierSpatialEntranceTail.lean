import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-! The original entrance cutoff tail in every spatial direction. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3000

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private fderiv_realEnvelopeMode_apply_space from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-- The discarded physical entrance rate and its first ordinary derivative
have a single cutoff cost from the unprojected ordinary order-eight norm. -/
theorem exists_spatialEntranceTail_value_and_derivative_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s n : ℕ) (_hs : 2 ≤ s) (Q : ℝ) (b : Axis) (a : HarmonicLp 1) (v : CylinderL2)
      (_hMatch : ∀ l, (fun k => v (l,k)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s a) l)
      {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderWeightedMode 4 (fun l k => v (l,k))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      let R (p : Space3 × ℝ) :=
        realEnvelopeMode (phaseModeDerivative Q b (sourceDensity s a)) p -
          (cylinderCutReadout n 0 p.2 p.1 v).re
      ContDiff ℝ 1 R ∧ ∀ p,
        |R p| ≤ K * ((1 + (n : ℝ) ^ 2)⁻¹) * B ∧
        ∀ i, |envelopeLineD R p i| ≤ K * ((1 + (n : ℝ) ^ 2)⁻¹) * B := by
  obtain ⟨K,hK,hTail⟩ := exists_evalMode_cylinderCut_jet_tail_bound
  obtain ⟨J,hJ,hJest⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s n hs Q b a v hMatch B hB hPrice R
  let d : CylinderL2 := cylinderCut n v - v
  let f : ModeDensity := fun l k => d (l,k)
  let A := phaseModeDerivative Q b (sourceDensity s a)
  let C : ModeDensity := fun l k => cylinderCut n v (l,k)
  have hf := measurable_cylinderL2Density d
  have hA := phaseModeDerivative_measurable Q b (sourceDensity_measurable s a)
  have hA₁ := modeSourceNorm_phaseModeDerivative_lt_top Q b 1 (sourceDensity_measurable s a)
    (((modeSourceNorm_order_mono hs 1 (sourceDensity s a)).trans_eq
      (modeSourceNorm_sourceDensity s a)).trans_lt enorm_lt_top)
  have hC := cutDensity_measurable n v
  have hC₁ := (cutPrice_finite 1 n v).1
  have h₁ : modeSourceNorm 1 1 f < (∞ : ℝ≥0∞) :=
    ((le_max_left _ _).trans (hJest 1 hf)).trans_lt <| ENNReal.mul_lt_top hJ <|
      (eLpNorm_cylinderWeightedMode_cut_sub_le n 3 1 v).trans_lt <|
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hPrice.trans_lt ENNReal.ofReal_lt_top)
  have hNeg (l : ℤ) : Measurable ((-A) l) := (hA l).neg
  have hCmeas : ∀ l, Measurable (C l) := hC
  have hCfinite : modeSourceNorm 1 1 C < (∞ : ℝ≥0∞) := hC₁
  have hMinus : -A = (fun l k => (-1 : ℂ) * A l k) := by funext l k; simp
  have hNeg₁ : modeSourceNorm 1 1 (-A) < (∞ : ℝ≥0∞) := by
    rw [hMinus, modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top hA₁
  have he (l : ℤ) : f l =ᵐ[volume] (C + -A) l := by
    have hPair : ∀ᵐ p ∂phaseFrequencyMeasure, d p = cylinderCut n v p - v p := Lp.coeFn_sub _ _
    have hPair' := (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable d).measurable
        ((Lp.stronglyMeasurable (cylinderCut n v)).measurable.sub (Lp.stronglyMeasurable v).measurable))).mp hPair
    have hAt := Measure.ae_count_iff.mp hPair' l
    filter_upwards [hAt, hMatch l] with k hk hm
    change d (l,k) = cylinderCut n v (l,k) + -A l k
    rw [hk, Pi.sub_apply, hm, sub_eq_add_neg]
  have hR : R = fun p => -realEnvelopeMode f p := by
    funext p
    unfold realEnvelopeMode
    rw [evalMode_congr_ae 0 p.2 p.1 he, evalMode_add 0 p.2 p.1
      (fun l => (hCmeas l).aestronglyMeasurable) (fun l => (hNeg l).aestronglyMeasurable) hCfinite hNeg₁,
      hMinus, evalMode_const_mul]
    simp only [neg_mul,one_mul,Complex.add_re,Complex.neg_re]
    simp only [R, realEnvelopeMode, cylinderCutReadout_apply]
    change (evalMode 0 A p.2 p.1).re - (evalMode 0 C p.2 p.1).re = _
    abel
  have hF := contDiff_realEnvelopeMode 1 hf h₁
  have hb : 0 ≤ K.toReal * ((1 + (n : ℝ) ^ 2)⁻¹) * B := by positivity
  have hJet {m : ℕ} (I : Fin m → Index) (hm : m ≤ 2) (p : Space3 × ℝ) :
      |realEnvelopeMode (fun l k => cylinderEnvelopeJet I Finset.univ d (l,k)) p| ≤
        K.toReal * ((1 + (n : ℝ) ^ 2)⁻¹) * B := by
    apply abs_realEnvelopeMode_le p hb
    have hcard : (Finset.univ : Finset (Fin m)).card ≤ 2 * 1 := by simpa using hm
    have hj := (hTail I Finset.univ 1 1 n hcard v 0 p.2 p.1).trans (mul_le_mul' le_rfl hPrice)
    rw [pow_one, ← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)] at hj
    exact hj
  rw [hR]
  refine ⟨hF.neg, fun p => ⟨?_,fun i => ?_⟩⟩
  · simpa [cylinderEnvelopeJet, f] using hJet (![] : Fin 0 → Index) (by decide) p
  · change |fderiv ℝ (-realEnvelopeMode f) p (axis i,0)| ≤ _
    rw [((hF.differentiable one_ne_zero p).hasFDerivAt.neg).fderiv]
    change |-(envelopeLineD (realEnvelopeMode f) p i)| ≤ _
    rw [abs_neg, fderiv_realEnvelopeMode_apply_space hf h₁]
    have he : (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ d (l,k)) =
        phaseModeDerivative 0 i f := by
      funext l k
      simp [cylinderEnvelopeJet, cylinderEnvelopeSymbol, f, phaseModeDerivative]
    rw [← he]
    exact hJet ![i.succ] (by decide) p

end QG.Scalar.Geometry.AuxiliaryPrice
