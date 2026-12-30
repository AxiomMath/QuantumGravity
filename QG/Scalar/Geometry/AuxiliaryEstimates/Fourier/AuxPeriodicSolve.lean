import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualInverse

/-! Contraction for the actual Fourier symbol and ADM residual on affine
periodic carrier data. The scalar hypotheses display the complete radius
and contraction conditions. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxRecDepth 800
set_option maxHeartbeats 1600000

def periodicResidualValue (c : Constants) (s : ℕ) {Q : ℝ}
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q) :
    AuxiliarySlot → ModeDensity :=
  rateValueModes c a (affineCarrierValues s H z) (affineCarrierRates s W z)

def periodicResidualFlux (s : ℕ) {Q : ℝ} (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q) : FluxModes :=
  fun i j => rateFluxModes a (affineCarrierValues s H z) (affineCarrierRates s W z) (j,i)

def periodicValueBall (h₀ : ℝ≥0∞) (ρ : ℝ) : ℝ≥0∞ := h₀ + affineValueConstant * ENNReal.ofReal ρ

def periodicRateBall (w₀ : ℝ≥0∞) (ρ : ℝ) : ℝ≥0∞ := w₀ + affineRateConstant * ENNReal.ofReal ρ

def periodicResidualSize (c : Constants) (s : ℕ) (K h w : ℝ≥0∞) : ℝ≥0∞ :=
  residualValueInverseConstant c * (valueResidualConstant c s (K * h) * (w * w)) +
    residualFluxInverseConstant c * (fluxResidualConstant s * (K * h * w))

def periodicResidualSlope (c : Constants) (s : ℕ) (K h w : ℝ≥0∞) : ℝ≥0∞ :=
  residualValueInverseConstant c * (valueResidualConstant c s (K * h + 1) *
    (w * affineRateConstant + affineRateConstant * w + K * affineValueConstant * (w * w))) +
  residualFluxInverseConstant c * (fluxResidualConstant s *
    (K * h * affineRateConstant + K * affineValueConstant * w))

private theorem periodicResidualSize_finite (c : Constants) (s : ℕ) {K h w : ℝ≥0∞}
    (hK : K < ∞) (hh : h < ∞) (hw : w < ∞) : periodicResidualSize c s K h w < ∞ := by
  unfold periodicResidualSize
  have hhK := ENNReal.mul_lt_top hK hh
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c) (ENNReal.mul_lt_top
      (valueResidualConstant_lt_top c s hhK) (ENNReal.mul_lt_top hw hw)),
    ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c) (ENNReal.mul_lt_top
      (fluxResidualConstant_lt_top s) (ENNReal.mul_lt_top hhK hw))⟩

/-- Real periodic Fourier fixed point on the declared ball. The finite ADM
coefficients are used in its value and divergence loads. The price and the
bounds in the hypotheses are independent of (Q). -/
theorem exists_periodicAuxiliarySolve {s : ℕ} {Q ρ : ℝ} (c : Constants) {q : ℝ≥0}
    (hρ : 0 ≤ ρ) (hq : q < 1)
    {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (hHr : ∀ j, ModeConjugateSymmetric (H j)) (hWr : ∀ j, ModeConjugateSymmetric (W j))
    (h₀f : h₀ < ∞) (w₀f : w₀ < ∞)
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀)
    (wFree₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hCenter : periodicResidualSize c s K h₀ w₀ ≤ ENNReal.ofReal ((1 - (q : ℝ)) * ρ))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞)) :
    ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
      auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (z j))) (7 * ρ) ∧
      ∀ j l, graphDensity s (z j) l =ᵐ[volume]
        residualInverseModes c Q (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l := by
  let h := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  let G := periodicResidualValue (Q := Q) c s a H W
  let F := periodicResidualFlux (Q := Q) s a H W
  let V := affineCarrierValues s H (Q := Q)
  let R := affineCarrierRates s W (Q := Q)
  have hhf : h < ∞ := ENNReal.add_lt_top.mpr ⟨h₀f,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hwf : w < ∞ := ENNReal.add_lt_top.mpr ⟨w₀f,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hVm (z : AuxiliaryModeGraph Q) := affineCarrierValues_measurable (s := s) hH z
  have hRm (z : AuxiliaryModeGraph Q) := affineCarrierRates_measurable (s := s) hW z
  have hGm (z) : ∀ j l, Measurable (G z j l) := rateValueModes_measurable c a (hVm z) (hRm z)
  have hFm (z) : ∀ i j l, Measurable (F z i j l) := fun i j =>
    rateFluxModes_measurable a (hVm z) (hRm z) (j,i)
  have hb₁ {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (i : ValueIndex) :
      modeSourceNorm s 1 (V z i) ≤ h :=
    (affineCarrierValues_bound z i).trans (add_le_add (hFree i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
  have hb₂ {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hW₀ : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i : RateIndex) :
      modeSourceNorm s p (R z i) ≤ w :=
    (affineCarrierRates_bound z i hp).trans (add_le_add (hW₀ i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
  have hc {z : AuxiliaryModeGraph Q} {b v : ℝ≥0∞}
      (hb : b ≤ h) (hbf : b < ∞)
      (hv : ∀ i, modeSourceNorm s 1 (V z i) ≤ b)
      (hv₁ : ∀ i, modeSourceNorm s 1 (R z i) ≤ v)
      (hv₂ : ∀ i, modeSourceNorm s 2 (R z i) ≤ v) (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z) (F z) j) ≤ periodicResidualSize c s K b v := by
    have hSmall : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * b) ≤ (r : ℝ≥0∞) := by
      refine (mul_le_mul_right (mul_le_mul_right hb _) _).trans ?_
      refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
      rwa [← mul_assoc]
    obtain ⟨h₁, h₂, hInf, hf₁, hf₂⟩ := rateResidualBudgets c ha (hVm z) (hRm z)
      hv hbf ((mul_le_mul_right hb _).trans hEval) hSmall hv₁ hv₂
    exact residualInverseCost (hGm z) (hFm z) h₁ h₂ hInf hf₁ hf₂ j
  have hcost {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z) (F z) j) < ∞ :=
    (hc le_rfl hhf (hb₁ hz) (hb₂ hz (Or.inl rfl) wFree₁) (hb₂ hz (Or.inr rfl) wFree₂) j).trans_lt
      (periodicResidualSize_finite c s hK hhf hwf)
  let T (z : AuxiliaryModeGraph Q) : AuxiliaryModeGraph Q :=
    if hz : ‖z‖ ≤ ρ then residualInverseGraph c (G z) (F z) (hcost hz) else 0
  have hT {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) :
      T z = residualInverseGraph c (G z) (F z) (hcost hz) := dite_eq_left hz
  have hreal (z) (hz : z ∈ RealAuxiliaryModeGraph s Q) (hzn : ‖z‖ ≤ ρ) :
      T z ∈ RealAuxiliaryModeGraph s Q := by
    rw [hT hzn]
    have hVr := affineCarrierValues_reality (s := s) hHr hz
    have hRr := affineCarrierRates_reality (s := s) hWr hz
    exact residualInverseGraph_reality c (hcost hzn)
      (fun j => rateValueModes_reality c a j hVr hRr)
      (fun i j => rateFluxModes_reality a (j,i) hVr hRr)
  have h0 : ‖T 0‖ ≤ (1 - (q : ℝ)) * ρ := by
    have h0n : ‖(0 : AuxiliaryModeGraph Q)‖ ≤ ρ := by simpa only [norm_zero] using hρ
    rw [hT h0n]
    have h0e : ‖(0 : AuxiliaryModeGraph Q)‖ₑ = 0 := by
      rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    have hv (i) : modeSourceNorm s 1 (V 0 i) ≤ h₀ := by
      refine (affineCarrierValues_bound (0 : AuxiliaryModeGraph Q) i).trans ?_
      simpa only [h0e, mul_zero, add_zero] using hFree i
    have hr {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (hW₀ : ∀ i, modeSourceNorm s p (W i) ≤ w₀)
        (i : RateIndex) : modeSourceNorm s p (R 0 i) ≤ w₀ := by
      refine (affineCarrierRates_bound (0 : AuxiliaryModeGraph Q) i hp).trans ?_
      simpa only [h0e, mul_zero, add_zero] using hW₀ i
    have hd : 0 ≤ (1 - (q : ℝ)) * ρ := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq.le)) hρ
    apply ENNReal.ofReal_le_ofReal_iff hd |>.mp
    rw [ofReal_norm]
    exact (residualInverseGraph_norm_le c (hcost h0n) (periodicResidualSize_finite c s hK h₀f w₀f)
      (hc (le_add_of_nonneg_right bot_le) h₀f hv (hr (Or.inl rfl) wFree₁) (hr (Or.inr rfl) wFree₂))).trans hCenter
  have hLip (z) (_ : z ∈ RealAuxiliaryModeGraph s Q) (z') (_ : z' ∈ RealAuxiliaryModeGraph s Q)
      (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) : ‖T z - T z'‖ ≤ (q : ℝ) * ‖z-z'‖ := by
    rw [hT hz, hT hz']
    let D := ‖z-z'‖ₑ
    obtain ⟨hg₁,hg₂,hgInf,hf₁,hf₂⟩ := rateResidualDifferenceBudgets c ha
      (hVm z) (hVm z') (hRm z) (hRm z') (hb₁ hz) (hb₁ hz') (affineCarrierValues_sub_bound H z z')
      hhf hK hwf hEval hTaylor (hb₂ hz (Or.inl rfl) wFree₁) (hb₂ hz (Or.inr rfl) wFree₂)
      (hb₂ hz' (Or.inl rfl) wFree₁) (hb₂ hz' (Or.inr rfl) wFree₂)
      (fun i => affineCarrierRates_sub_bound W z z' i (Or.inl rfl))
      (fun i => affineCarrierRates_sub_bound W z z' i (Or.inr rfl))
    have hB (j) : auxModeCost s Q (residualInverseModes c Q (G z - G z') (F z - F z') j) ≤
        (q : ℝ≥0∞) * D := by
      refine (residualInverseCost
        (fun i l => (hGm z i l).sub (hGm z' i l)) (fun i j l => (hFm z i j l).sub (hFm z' i j l))
        hg₁ hg₂ hgInf hf₁ hf₂ j).trans ?_
      calc
        _ = periodicResidualSlope c s K h w * D := by unfold periodicResidualSlope; ring
        _ ≤ _ := mul_le_mul_left hSlope _
    have hp : 0 ≤ (q : ℝ) * ‖z-z'‖ := by positivity
    apply ENNReal.ofReal_le_ofReal_iff hp |>.mp
    rw [ofReal_norm, ENNReal.ofReal_mul q.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact residualInverseGraph_sub_norm_le c (hcost hz) (hcost hz')
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp)) hB
  obtain ⟨z, hz, hzn, hfix, hprice, _⟩ := exists_pricedFixedPoint T hρ hq hreal h0 hLip
  refine ⟨z, hz, hzn, hprice, fun j l => ?_⟩
  have h : residualInverseGraph c (G z) (F z) (hcost hzn) = z := (hT hzn).symm.trans hfix
  have he : graphDensity s (z j) l =ᵐ[volume]
      graphDensity s (residualInverseGraph c (G z) (F z) (hcost hzn) j) l := by
    rw [h]
  exact he.trans (graphDensity_graphOfPrice (hcost hzn j) l)

end QG.Scalar.Geometry.AuxiliaryPrice
