import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationSlope

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

/-- Smooth translation orbit of the original modal fixed point in the
same weighted graph in which it was constructed. -/
theorem initialAux_translationOrbit_smooth_of_sourceMoments {s : ℕ} {Q ρ : ℝ} (c : Constants)
    (P : CoefficientSeries) {r q : ℝ≥0} {K b : ℝ≥0∞}
    (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius) (hK : K < (∞ : ℝ≥0∞))
    (hq : q < 1)
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j)))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l)) (hb : b < (∞ : ℝ≥0∞))
    (hV : ∀ i, modeSourceNorm s 1 (H i) ≤ b)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ b)
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ b)
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) < (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤ (q : ℝ≥0∞))
    (z : AuxiliaryModeGraph Q) (hz : ‖z‖ < ρ)
    (hGraph : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
        (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (z j)) := by
  apply contDiff_physicalTranslateAuxiliaryModeGraph_of_translatedPeriodicUpdate c
    (fun j => coordinateTaylorCoefficient (P j)) H W z hGraph
  intro x
  let z' : AuxiliaryModeGraph Q := fun j => physicalTranslateModeGraph s x (z j)
  have hnorm : ‖z'‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j => by
        rw [show ‖z' j‖ = ‖z j‖ from norm_physicalTranslateModeGraph s x (z j)]
        exact norm_le_pi_norm z j
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z')).mpr fun j => by
        rw [← show ‖z' j‖ = ‖z j‖ from norm_physicalTranslateModeGraph s x (z j)]
        exact norm_le_pi_norm z' j
  have hz' : ‖z'‖ < ρ := hnorm.trans_lt hz
  have hVf : periodicValueBall b ρ < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr
    ⟨hb, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hV' (i : ValueIndex) : modeSourceNorm s 1 (affineCarrierValues s
      (fun i => physicalTranslateModes Q x (H i)) z' i) ≤ periodicValueBall b ρ := by
    refine (affineCarrierValues_bound z' i).trans (add_le_add ?_ (mul_le_mul_right ?_ _))
    · rw [modeSourceNorm_physicalTranslation s 1 Q x (hH i)]
      exact hV i
    · simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz'.le
  have hShort : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) < (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans_lt ?_
    rwa [← mul_assoc]
  refine ⟨contDiffAt_translatedPeriodicUpdate_of_sourceMoments c P hr hR hH hW
    (fun i => (hV i).trans_lt hb) (fun i => (hW₁ i).trans_lt hb) (fun i => (hW₂ i).trans_lt hb)
    hmV hmW₁ hmW₂ (x, z') hVf hV' hShort, q, ρ - ‖z'‖, hq, sub_pos.mpr hz', ?_⟩
  apply (translatedPeriodicUpdate_ball_bounds c hK ha hH hW hb hb hV hW₁ hW₂
    hEval hTaylor.le hSlope x).1.mono
  intro y hy
  have hdist := Metric.mem_ball.mp hy
  have hbound := norm_le_insert' y z'
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [dist_eq_norm] at hdist
  linarith

/-- Physical smoothness of the original modal fixed point, using the
ordinary translation orbit in its original weighted graph. -/
theorem initialAux_smooth_of_sourceMoments {s : ℕ} {Q ρ : ℝ} (c : Constants)
    (P : CoefficientSeries) {r q : ℝ≥0} {K b : ℝ≥0∞}
    (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius) (hK : K < (∞ : ℝ≥0∞))
    (hq : q < 1)
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j)))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l)) (hb : b < (∞ : ℝ≥0∞))
    (hV : ∀ i, modeSourceNorm s 1 (H i) ≤ b)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ b)
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ b)
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) < (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤ (q : ℝ≥0∞))
    (z : AuxiliaryModeGraph Q) (hz : ‖z‖ < ρ)
    (hGraph : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
        (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f :=
  reconstructedAux_smooth_of_translationOrbit z
    (initialAux_translationOrbit_smooth_of_sourceMoments c P hr hR hK hq ha hH hW hb hV hW₁ hW₂
      hmV hmW₁ hmW₂ hEval hTaylor hSlope z hz hGraph)

end QG.Scalar.Geometry.AuxiliaryPrice
