import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve

/-! The Fourier correction about developed data uses the difference of the
two ADM residuals, with the old background evaluated at its own rates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxRecDepth 1000
set_option maxHeartbeats 2200000

def periodicResidualDifferenceSize (c : Constants) (s : ℕ) (K h w dh dw : ℝ≥0∞) : ℝ≥0∞ :=
  residualValueInverseConstant c * (valueResidualConstant c s (K * h + 1) *
    (w * dw + dw * w + K * dh * (w * w))) +
  residualFluxInverseConstant c * (fluxResidualConstant s * (K * h * dw + K * dh * w))

private theorem periodicResidualDifferenceSize_finite (c : Constants) (s : ℕ)
    {K h w dh dw : ℝ≥0∞} (hK : K < ∞) (hh : h < ∞) (hw : w < ∞)
    (hdh : dh < ∞) (hdw : dw < ∞) : periodicResidualDifferenceSize c s K h w dh dw < ∞ := by
  have hCoeff := valueResidualConstant_lt_top c s
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hK hh, ENNReal.one_lt_top⟩)
  have hV := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hw hdw, ENNReal.mul_lt_top hdw hw⟩,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hdh) (ENNReal.mul_lt_top hw hw)⟩
  have hF := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hh) hdw,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hdh) hw⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c)
    (ENNReal.mul_lt_top hCoeff hV), ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c)
    (ENNReal.mul_lt_top (fluxResidualConstant_lt_top s) hF)⟩

private theorem periodicResidualDifferenceSize_slope_mul (c : Constants) (s : ℕ) (K h w D : ℝ≥0∞) :
    periodicResidualDifferenceSize c s K h w (affineValueConstant * D) (affineRateConstant * D) =
      periodicResidualSlope c s K h w * D := by
  unfold periodicResidualDifferenceSize periodicResidualSlope
  ring

theorem residualInverseDifference_cost {s : ℕ} {Q : ℝ} (c : Constants) {r : ℝ≥0} {K : ℝ≥0∞}
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity} {h w dh dw : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hVal : ∀ i, modeSourceNorm s 1 (H i) ≤ h) (hVal' : ∀ i, modeSourceNorm s 1 (H' i) ≤ h)
    (hdVal : ∀ i, modeSourceNorm s 1 (H i - H' i) ≤ dh)
    (hh : h < ∞) (hK : K < ∞) (hw : w < ∞)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * h ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞))
    (h₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (h₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w)
    (h₁' : ∀ i, modeSourceNorm s 1 (W' i) ≤ w) (h₂' : ∀ i, modeSourceNorm s 2 (W' i) ≤ w)
    (hd₁ : ∀ i, modeSourceNorm s 1 (W i - W' i) ≤ dw)
    (hd₂ : ∀ i, modeSourceNorm s 2 (W i - W' i) ≤ dw) (j : AuxiliarySlot) :
    auxModeCost s Q (residualInverseModes c Q
      (rateValueModes c a H W - rateValueModes c a H' W')
      (fun i j => rateFluxModes a H W (j,i) - rateFluxModes a H' W' (j,i)) j) ≤
      periodicResidualDifferenceSize c s K h w dh dw := by
  obtain ⟨hG₁, hG₂, hGInf, hF₁, hF₂⟩ := rateResidualDifferenceBudgets c ha hH hH' hW hW'
    hVal hVal' hdVal hh hK hw hEval hTaylor h₁ h₂ h₁' h₂' hd₁ hd₂
  exact residualInverseCost
    (fun j l => (rateValueModes_measurable c a hH hW j l).sub (rateValueModes_measurable c a hH' hW' j l))
    (fun i j l => (rateFluxModes_measurable a hH hW (j,i) l).sub
      (rateFluxModes_measurable a hH' hW' (j,i) l)) hG₁ hG₂ hGInf hF₁ hF₂ j

private theorem modeNorm_sub_le (s : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : ModeDensity) :
    modeSourceNorm s p (f - g) ≤ modeSourceNorm s p f + modeSourceNorm s p g := by
  unfold modeSourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  have he : weightedMode s (f - g) l = weightedMode s f l - weightedMode s g l := by
    funext k
    simp only [weightedMode, Pi.sub_apply, mul_sub]
  rw [he]
  exact eLpNorm_sub_le hp

private theorem modeReality_sub {f g : ModeDensity} (hf : ModeConjugateSymmetric f)
    (hg : ModeConjugateSymmetric g) : ModeConjugateSymmetric (f - g) := by
  intro l
  filter_upwards [hf l, hg l] with k hk hk'
  simp only [Pi.sub_apply, hk, hk', star_sub]

/-- Solve the subtracted Fourier equation on the correction ball. The old
values and rates are arbitrary developed background entries. The small
forcing is measured by their changes before insertion of the correction. -/
theorem exists_periodicAuxiliaryReopen {s : ℕ} {Q ρ : ℝ} (c : Constants) {q r : ℝ≥0}
    (hρ : 0 ≤ ρ) (hq : q < 1) {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H H₀ : ValueIndex → ModeDensity} {W W₀ : RateIndex → ModeDensity} {h₀ w₀ dh dw : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hH₀ : ∀ j l, Measurable (H₀ j l))
    (hW : ∀ j l, Measurable (W j l)) (hW₀ : ∀ j l, Measurable (W₀ j l))
    (hHr : ∀ j, ModeConjugateSymmetric (H j)) (hH₀r : ∀ j, ModeConjugateSymmetric (H₀ j))
    (hWr : ∀ j, ModeConjugateSymmetric (W j)) (hW₀r : ∀ j, ModeConjugateSymmetric (W₀ j))
    (hh₀ : h₀ < ∞) (hw₀ : w₀ < ∞) (hdh : dh < ∞) (hdw : dw < ∞)
    (hNew : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀) (hOld : ∀ i, modeSourceNorm s 1 (H₀ i) ≤ h₀)
    (hNew₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀) (hNew₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hOld₁ : ∀ i, modeSourceNorm s 1 (W₀ i) ≤ w₀) (hOld₂ : ∀ i, modeSourceNorm s 2 (W₀ i) ≤ w₀)
    (dhCenter : ∀ i, modeSourceNorm s 1 (affineCarrierValues s H (0 : AuxiliaryModeGraph Q) i - H₀ i) ≤ dh)
    (dwCenter₁ : ∀ i, modeSourceNorm s 1 (affineCarrierRates s W (0 : AuxiliaryModeGraph Q) i - W₀ i) ≤ dw)
    (dwCenter₂ : ∀ i, modeSourceNorm s 2 (affineCarrierRates s W (0 : AuxiliaryModeGraph Q) i - W₀ i) ≤ dw)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hCenter : periodicResidualDifferenceSize c s K h₀ w₀ dh dw ≤ ENNReal.ofReal ((1 - (q : ℝ)) * ρ))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞)) :
    ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
      auxPrice Q s (reconstructedAux Q (fun j => graphDensity s (z j))) (7 * ρ) ∧
      ∀ j l, graphDensity s (z j) l =ᵐ[volume]
        residualInverseModes c Q (periodicResidualValue c s a H W z - rateValueModes c a H₀ W₀)
          (periodicResidualFlux s a H W z - fun i j => rateFluxModes a H₀ W₀ (j,i)) j l := by
  let h := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  let V := affineCarrierValues s H (Q := Q)
  let R := affineCarrierRates s W (Q := Q)
  let G := periodicResidualValue (Q := Q) c s a H W
  let F := periodicResidualFlux (Q := Q) s a H W
  let G₀ := rateValueModes c a H₀ W₀
  let F₀ : FluxModes := fun i j => rateFluxModes a H₀ W₀ (j,i)
  have hh : h < ∞ := ENNReal.add_lt_top.mpr ⟨hh₀,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hw : w < ∞ := ENNReal.add_lt_top.mpr ⟨hw₀,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hV (z : AuxiliaryModeGraph Q) := affineCarrierValues_measurable (s := s) hH z
  have hR (z : AuxiliaryModeGraph Q) := affineCarrierRates_measurable (s := s) hW z
  have hVb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (i : ValueIndex) :
      modeSourceNorm s 1 (V z i) ≤ h :=
    (affineCarrierValues_bound z i).trans (add_le_add (hNew i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
  have hRb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hb : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i : RateIndex) : modeSourceNorm s p (R z i) ≤ w :=
    (affineCarrierRates_bound z i hp).trans (add_le_add (hb i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
  have hcost {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z - G₀) (F z - F₀) j) < ∞ := by
    have hV₀ (i : ValueIndex) : modeSourceNorm s 1 (H₀ i) ≤ h := (hOld i).trans (le_add_of_nonneg_right bot_le)
    have hW₀₁ (i : RateIndex) : modeSourceNorm s 1 (W₀ i) ≤ w := (hOld₁ i).trans (le_add_of_nonneg_right bot_le)
    have hW₀₂ (i : RateIndex) : modeSourceNorm s 2 (W₀ i) ≤ w := (hOld₂ i).trans (le_add_of_nonneg_right bot_le)
    have hB := residualInverseDifference_cost (Q := Q) c ha (hV z) hH₀ (hR z) hW₀
      (hVb hz) hV₀ (fun i => (modeNorm_sub_le s le_rfl (V z i) (H₀ i)).trans (add_le_add (hVb hz i) (hV₀ i)))
      hh hK hw hEval hTaylor (hRb hz (Or.inl rfl) hNew₁) (hRb hz (Or.inr rfl) hNew₂) hW₀₁ hW₀₂
      (fun i => (modeNorm_sub_le s le_rfl (R z i) (W₀ i)).trans (add_le_add (hRb hz (Or.inl rfl) hNew₁ i) (hW₀₁ i)))
      (fun i => (modeNorm_sub_le s (by norm_num) (R z i) (W₀ i)).trans
        (add_le_add (hRb hz (Or.inr rfl) hNew₂ i) (hW₀₂ i))) j
    exact hB.trans_lt (periodicResidualDifferenceSize_finite c s hK hh hw
      (ENNReal.add_lt_top.mpr ⟨hh, hh⟩) (ENNReal.add_lt_top.mpr ⟨hw, hw⟩))
  let T (z : AuxiliaryModeGraph Q) :=
    if hz : ‖z‖ ≤ ρ then residualInverseGraph c (G z - G₀) (F z - F₀) (hcost hz) else 0
  have hT {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) :
      T z = residualInverseGraph c (G z - G₀) (F z - F₀) (hcost hz) := dite_eq_left hz
  have hReal (z : AuxiliaryModeGraph Q) (hz : z ∈ RealAuxiliaryModeGraph s Q) (hn : ‖z‖ ≤ ρ) :
      T z ∈ RealAuxiliaryModeGraph s Q := by
    rw [hT hn]
    have hVr := affineCarrierValues_reality (s := s) hHr hz
    have hRr := affineCarrierRates_reality (s := s) hWr hz
    exact residualInverseGraph_reality c (hcost hn)
      (fun j => modeReality_sub (rateValueModes_reality c a j hVr hRr) (rateValueModes_reality c a j hH₀r hW₀r))
      (fun i j => modeReality_sub (rateFluxModes_reality a (j,i) hVr hRr) (rateFluxModes_reality a (j,i) hH₀r hW₀r))
  have h0 : ‖T 0‖ ≤ (1 - (q : ℝ)) * ρ := by
    have h0n : ‖(0 : AuxiliaryModeGraph Q)‖ ≤ ρ := by simpa only [norm_zero] using hρ
    rw [hT h0n]
    have h0e : ‖(0 : AuxiliaryModeGraph Q)‖ₑ = 0 := by
      rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    have hV0 (i : ValueIndex) : modeSourceNorm s 1 (V 0 i) ≤ h₀ := by
      refine (affineCarrierValues_bound (0 : AuxiliaryModeGraph Q) i).trans ?_
      simpa only [h0e, mul_zero, add_zero] using hNew i
    have hR0 {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (hb : ∀ i, modeSourceNorm s p (W i) ≤ w₀)
        (i : RateIndex) : modeSourceNorm s p (R 0 i) ≤ w₀ := by
      refine (affineCarrierRates_bound (0 : AuxiliaryModeGraph Q) i hp).trans ?_
      simpa only [h0e, mul_zero, add_zero] using hb i
    have hFinit := periodicResidualDifferenceSize_finite c s hK hh₀ hw₀ hdh hdw
    have hB := residualInverseDifference_cost (Q := Q) c ha (hV 0) hH₀ (hR 0) hW₀ hV0 hOld
      dhCenter hh₀ hK hw₀ ((mul_le_mul_right (le_add_of_nonneg_right bot_le : h₀ ≤ h) _).trans hEval)
      ((mul_le_mul_right (mul_le_mul_right (le_add_of_nonneg_right bot_le : h₀ ≤ h) _) _).trans hTaylor)
      (hR0 (Or.inl rfl) hNew₁) (hR0 (Or.inr rfl) hNew₂) hOld₁ hOld₂ dwCenter₁ dwCenter₂
    have hpos : 0 ≤ (1 - (q : ℝ)) * ρ := mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hq.le)) hρ
    apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
    rw [ofReal_norm]
    exact (residualInverseGraph_norm_le c (hcost h0n) hFinit hB).trans hCenter
  have hLip (z) (_ : z ∈ RealAuxiliaryModeGraph s Q) (z') (_ : z' ∈ RealAuxiliaryModeGraph s Q)
      (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) : ‖T z - T z'‖ ≤ (q : ℝ) * ‖z - z'‖ := by
    rw [hT hz, hT hz']
    let D := ‖z - z'‖ₑ
    have hB (j : AuxiliarySlot) : auxModeCost s Q (residualInverseModes c Q
        ((G z - G₀) - (G z' - G₀)) ((F z - F₀) - (F z' - F₀)) j) ≤ (q : ℝ≥0∞) * D := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      refine (residualInverseDifference_cost c ha (hV z) (hV z') (hR z) (hR z')
        (hVb hz) (hVb hz') (affineCarrierValues_sub_bound H z z') hh hK hw hEval hTaylor
        (hRb hz (Or.inl rfl) hNew₁) (hRb hz (Or.inr rfl) hNew₂)
        (hRb hz' (Or.inl rfl) hNew₁) (hRb hz' (Or.inr rfl) hNew₂)
        (fun i => affineCarrierRates_sub_bound W z z' i (Or.inl rfl))
        (fun i => affineCarrierRates_sub_bound W z z' i (Or.inr rfl)) j).trans ?_
      calc
        _ = periodicResidualSlope c s K h w * D := periodicResidualDifferenceSize_slope_mul c s K h w D
        _ ≤ _ := mul_le_mul_left hSlope _
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (q : ℝ) * ‖z - z'‖)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul q.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact residualInverseGraph_sub_norm_le c (hcost hz) (hcost hz')
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top) hB
  obtain ⟨z, hz, hzn, hfix, hp, _⟩ := exists_pricedFixedPoint T hρ hq hReal h0 hLip
  refine ⟨z, hz, hzn, hp, fun j l => ?_⟩
  have he : residualInverseGraph c (G z - G₀) (F z - F₀) (hcost hzn) = z := (hT hzn).symm.trans hfix
  have hj := graphDensity_graphOfPrice (hcost hzn j) l
  change graphDensity s ((residualInverseGraph c (G z - G₀) (F z - F₀) (hcost hzn)) j) l =ᵐ[volume] _ at hj
  rw [he] at hj
  exact hj

end QG.Scalar.Geometry.AuxiliaryPrice
