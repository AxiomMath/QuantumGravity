import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth

/-! The same reopened Fourier solution is smooth at every physical phase,
given the higher moments of the two developed source lists. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private theorem strict_of_double_bound {a : ℝ≥0∞} {r : ℝ≥0}
    (hr : 0 < r) (h : 2 * a ≤ (r : ℝ≥0∞)) : a < (r : ℝ≥0∞) := by
  have haf : a < (∞ : ℝ≥0∞) := (le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt
    (h.trans_lt ENNReal.coe_lt_top)
  have hreal : 2 * a.toReal ≤ (r : ℝ) := by
    have he := ENNReal.toReal_mono ENNReal.coe_ne_top h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal] using he
  apply (ENNReal.toReal_lt_toReal haf.ne ENNReal.coe_ne_top).mp
  rw [ENNReal.coe_toReal]
  nlinarith [show (0 : ℝ) < r from hr]

theorem reconstructedAux_smooth_reopen_of_sourceMoments {s : ℕ} {Q ρ : ℝ} {q : ℝ≥0}
    (c : Constants) (P : CoefficientSeries) {r : ℝ≥0} (hr : 0 < r)
    (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius) {K : ℝ≥0∞} (hK : K < (∞ : ℝ≥0∞))
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j)))
    {H H₀ : ValueIndex → ModeDensity} {W W₀ : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hH₀ : ∀ j l, Measurable (H₀ j l))
    (hW : ∀ j l, Measurable (W j l)) (hW₀ : ∀ j l, Measurable (W₀ j l))
    (h₀f : h₀ < (∞ : ℝ≥0∞)) (w₀f : w₀ < (∞ : ℝ≥0∞))
    (hV : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀) (hV₀ : ∀ i, modeSourceNorm s 1 (H₀ i) ≤ h₀)
    (w₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀) (w₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (w₀₁ : ∀ i, modeSourceNorm s 1 (W₀ i) ≤ w₀) (w₀₂ : ∀ i, modeSourceNorm s 2 (W₀ i) ≤ w₀)
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmV₀ : ∀ i n, sourceMoment s 1 envelopeFrequency (H₀ i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₀₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W₀ i) n < (∞ : ℝ≥0∞))
    (hmW₀₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W₀ i) n < (∞ : ℝ≥0∞))
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞))
    (hq : q < 1) (z old : AuxiliaryModeGraph Q) (hz : ‖z‖ < ρ)
    (hOld : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity s (old j) l =ᵐ[volume]
        residualInverseModes c Q (rateValueModes c a H₀ W₀) (fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (h : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
        (periodicResidualValue c s a H W z - rateValueModes c a H₀ W₀)
        (periodicResidualFlux s a H W z - fun i j => rateFluxModes a H₀ W₀ (j,i)) j l) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f := by
  have ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) < (r : ℝ≥0∞) :=
    strict_of_double_bound hr (by simpa only [← mul_assoc] using hTaylor)
  have hbfin : periodicValueBall h₀ ρ < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.mpr ⟨h₀f, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have ht₀ : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h₀) < (r : ℝ≥0∞) :=
    (mul_le_mul_right (mul_le_mul_right (le_add_of_nonneg_right bot_le : h₀ ≤ periodicValueBall h₀ ρ) _) _).trans_lt ht
  have hOldSmooth := contDiff_translatedDevelopedResidual c P hr hR hH₀ hW₀ h₀f hV₀
    (fun i => (w₀₁ i).trans_lt w₀f) (fun i => (w₀₂ i).trans_lt w₀f) hmV₀ hmW₀₁ hmW₀₂ ht₀ old hOld
  refine reconstructedAux_smooth_of_translatedReopenUpdate c hK ha hH hW h₀f w₀f hV w₁ w₂
    hEval hTaylor hSlope hq z old hz hOld h fun x => ?_
  let z' : AuxiliaryModeGraph Q := fun j => physicalTranslateModeGraph s x (z j)
  have hBall (i : ValueIndex) : modeSourceNorm s 1 (affineCarrierValues s
      (fun i => physicalTranslateModes Q x (H i)) z' i) ≤ periodicValueBall h₀ ρ := by
    apply (affineCarrierValues_bound z' i).trans
    apply add_le_add
    · rw [modeSourceNorm_physicalTranslation s 1 Q x (hH i)]
      exact hV i
    · have hz' : ‖z'‖ ≤ ρ := by
        change ‖fun j => physicalTranslateModeGraph s x (z j)‖ ≤ ρ
        simpa only [norm_physicalTranslateAuxiliaryModeGraph] using hz.le
      exact mul_le_mul_right (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz') _
  refine contDiffAt_translatedReopenUpdate_of_parts c _ H W old (x,z') ?_ hOldSmooth
  exact contDiffAt_translatedPeriodicUpdate_of_sourceMoments c P hr hR hH hW
    (fun i => (hV i).trans_lt h₀f) (fun i => (w₁ i).trans_lt w₀f) (fun i => (w₂ i).trans_lt w₀f)
    hmV hmW₁ hmW₂ (x,z') hbfin hBall ht

end QG.Scalar.Geometry.AuxiliaryPrice
