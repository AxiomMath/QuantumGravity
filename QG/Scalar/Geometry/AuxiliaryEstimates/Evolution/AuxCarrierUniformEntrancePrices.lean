import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialRatePrices

/-! Cutoff entrance rates from the original weighted Fourier (L^1) price. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

theorem modeSourceNorm_cylinderCut_le_of_ae (s n : ℕ) (v : CylinderL2) (f : ModeDensity)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2) :
    modeSourceNorm s 1 (fun l ξ => cylinderCut n v (l,ξ)) ≤ modeSourceNorm s 1 f := by
  have hcut : ⇑(cylinderCut n v) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (fun p => f p.1 p.2) := by
    filter_upwards [cylinderCut_ae n v,hv] with p hp hf
    by_cases h : p ∈ cylinderCutSet n
    · simpa only [indicator_of_mem h, hf] using hp
    · simpa only [indicator_of_notMem h] using hp
  unfold modeSourceNorm
  apply ENNReal.tsum_le_tsum
  intro l
  apply eLpNorm_mono_ae (weightedMode_measurable (cutDensity_measurable n v l).aestronglyMeasurable)
  filter_upwards [cylinder_ae_section hcut l] with ξ hξ
  simp only [weightedMode, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖cylinderCut n v (l,ξ)‖ ≤ ‖f l ξ‖
  rw [hξ]
  by_cases h : (l,ξ) ∈ cylinderCutSet n
  · rw [indicator_of_mem h]
  · simpa only [indicator_of_notMem h, norm_zero] using norm_nonneg (f l ξ)

/-- A first ordinary derivative and the lifted derivative at cost (Q)
share the order-one Fourier (L^1) entrance price uniformly in the
carrier and cutoff. -/
theorem exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Q : ℝ), 1 ≤ Q → ∀ (n : ℕ) (v : CylinderL2) (f : ModeDensity)
      {E : ℝ}, 0 ≤ E →
      (⇑v =ᵐ[phaseFrequencyMeasure] fun p => f p.1 p.2) →
      modeSourceNorm 1 1 f ≤ ENNReal.ofReal E →
      ∀ p : Space3 × ℝ,
        |(cylinderCutReadout n 0 p.2 p.1 v).re| ≤ K * E ∧
        (∀ i, |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i v)).re| ≤ K * E) ∧
        |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 v)).re| ≤ K * Q * E := by
  let N := ‖(auxFourierNormalization : ℂ)‖
  let K := 2 * N
  have hN : 0 ≤ N := norm_nonneg _
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro Q hQ n v f E hE hv hE₁ p
  let F : ModeDensity := fun l ξ => cylinderCut n v (l,ξ)
  have hF : ∀ l, Measurable (F l) := cutDensity_measurable n v
  have hF₁ : modeSourceNorm 1 1 F ≤ ENNReal.ofReal E :=
    (modeSourceNorm_cylinderCut_le_of_ae 1 n v f hv).trans hE₁
  have hNK : N ≤ K := by dsimp only [K]; linarith
  have hVal : |realEnvelopeMode F p| ≤ N * E := by
    apply abs_realEnvelopeMode_le p (mul_nonneg hN hE)
    rw [ENNReal.ofReal_mul hN,ofReal_norm]
    exact (evalMode_enorm_le (s := 1) 0 p.2 p.1 fun l => (hF l).aestronglyMeasurable).trans
      (mul_le_mul_right hF₁ _)
  have hD (P : ℝ) (i : Axis) :
      |realEnvelopeMode (phaseModeDerivative P i F) p| ≤ N * (1 + |P|) * E := by
    have hp : 0 ≤ 1 + |P| := by positivity
    apply abs_realEnvelopeMode_le p (by positivity)
    have h := (evalMode_enorm_le (s := 0) 0 p.2 p.1
      (fun l => (phaseModeDerivative_measurable P i hF l).aestronglyMeasurable)).trans
      (mul_le_mul_right ((modeSourceNorm_phaseModeDerivative_le P i 0 hF).trans
        (mul_le_mul_right hF₁ _)) _)
    have hNorm : ‖((1 + |P| : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (1 + |P|) := by
      rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hp]
    rw [ENNReal.ofReal_mul (mul_nonneg hN hp), ENNReal.ofReal_mul hN, ← hNorm, mul_assoc]
    simpa only [N,ofReal_norm] using h
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [cylinderCutReadout_apply]
    exact hVal.trans (mul_le_mul_of_nonneg_right hNK hE)
  · rw [cylinderCutReadout_cutDerivative]
    exact (by simpa only [abs_zero,add_zero,mul_one] using hD 0 i :
      |realEnvelopeMode (phaseModeDerivative 0 i F) p| ≤ N * E).trans
      (mul_le_mul_of_nonneg_right hNK hE)
  · rw [cylinderCutReadout_cutDerivative]
    refine (hD Q 2).trans ?_
    rw [abs_of_nonneg (zero_le_one.trans hQ)]
    calc
      _ ≤ N * (2 * Q) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hN) hE
      _ = _ := by dsimp only [K]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
