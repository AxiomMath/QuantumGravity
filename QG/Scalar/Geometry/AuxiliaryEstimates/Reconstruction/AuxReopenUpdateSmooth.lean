import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceUpdate

/-! Smooth physical translation of the original auxiliary reopening update. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private theorem smoothTranslatedSources {s : ℕ} (Q : ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hV : ∀ i, modeSourceNorm s 1 (H i) < (∞ : ℝ≥0∞))
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞)) :
    ∃ h : Space3 → ValueIndex → HarmonicLp 1, ∃ w : Space3 → RateIndex → RateSource,
      ContDiff ℝ (∞ : ℕ∞ω) h ∧ ContDiff ℝ (∞ : ℕ∞ω) w ∧
      (∀ x i l, sourceDensity s (h x i) l =ᵐ[volume] physicalTranslateModes Q x (H i) l) ∧
      (∀ x i l, intersectionDensity s (w x i) l =ᵐ[volume] physicalTranslateModes Q x (W i) l) := by
  choose h hh hd using fun i => contDiff_sourcePhysicalTranslation Q (hH i) (hV i) (hmV i)
  choose w hw wd using fun i => contDiff_ratePhysicalTranslation Q (hW i) (hW₁ i) (hW₂ i) (hmW₁ i) (hmW₂ i)
  exact ⟨fun x i => h i x, fun x i => w i x, contDiff_pi.mpr hh, contDiff_pi.mpr hw,
    fun x i => hd i x, fun x i => wd i x⟩

private theorem coefficientBall_open {E : Type} [NormedAddCommGroup E]
    {h : E → ValueIndex → HarmonicLp 1} (hh : Continuous h) (s : ℕ) (r : ℝ≥0) :
    IsOpen {x | normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h x‖ₑ) < (r : ℝ≥0∞)} :=
  isOpen_lt ((ENNReal.continuous_const_mul (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top).ne).comp
    ((ENNReal.continuous_const_mul (by simp)).comp hh.enorm)) continuous_const

private theorem withinCoefficientBall {s : ℕ} {r : ℝ≥0}
    (h : ValueIndex → HarmonicLp 1) (ft : ValueIndex → ModeDensity) {b : ℝ≥0∞}
    (hD : ∀ i l, sourceDensity s (h i) l =ᵐ[volume] ft i l)
    (hb : ∀ i, modeSourceNorm s 1 (ft i) ≤ b) (hbfin : b < (∞ : ℝ≥0∞))
    (hr : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * b) < (r : ℝ≥0∞)) :
    normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h‖ₑ) < (r : ℝ≥0∞) := by
  have hnorm : ‖h‖ₑ ≤ b := by
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hbfin.ne]
    apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    intro i
    have hi := hb i
    rw [← modeSourceNorm_congr_ae (hD i), modeSourceNorm_sourceDensity] at hi
    exact ENNReal.toReal_mono hbfin.ne hi
  exact (mul_le_mul_right (mul_le_mul_right hnorm _) _).trans_lt hr

private theorem translatedPeriodicUpdate_matches {Q : ℝ} (s : ℕ) (c : Constants) (P : CoefficientSeries)
    {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (p : Space3 × AuxiliaryModeGraph Q) (h : ValueIndex → HarmonicLp 1) (w : RateIndex → RateSource)
    (hD : ∀ i l, sourceDensity s (h i) l =ᵐ[volume]
      affineCarrierValues s (fun i => physicalTranslateModes Q p.1 (H i)) p.2 i l)
    (wD : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume]
      affineCarrierRates s (fun i => physicalTranslateModes Q p.1 (W i)) p.2 i l)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h‖ₑ) < (r : ℝ≥0∞)) :
    translatedPeriodicUpdate s c (fun j => coordinateTaylorCoefficient (P j)) H W p =
      sourceUpdate s c P h w := by
  let a := fun j => coordinateTaylorCoefficient (P j)
  let G := periodicResidualValue c s a (fun i => physicalTranslateModes Q p.1 (H i))
    (fun i => physicalTranslateModes Q p.1 (W i)) p.2
  let F := periodicResidualFlux s a (fun i => physicalTranslateModes Q p.1 (H i))
    (fun i => physicalTranslateModes Q p.1 (W i)) p.2
  have hrep (j l) : graphDensity s (sourceUpdate (Q := Q) s c P h w j) l =ᵐ[volume]
      residualInverseModes c Q G F j l := sourceUpdate_density s c P hr hR h w ht hD wD j l
  have hc (j : AuxiliarySlot) : auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞) := by
    rw [← auxModeCost_congr_ae (hrep j)]
    exact (auxModeCost_graphDensity_le s _).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  change (if h : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞)
    then residualInverseGraph c G F h else 0) = _
  rw [dite_eq_left hc]
  funext j
  exact modeGraph_eq_of_density_ae s fun l => (graphDensity_graphOfPrice (hc j) l).trans (hrep j l).symm

/-- The update in the original graph is smooth near any pair at which the
affine value inputs are inside the coefficient radius. -/
theorem contDiffAt_translatedPeriodicUpdate_of_sourceMoments {s : ℕ} {Q : ℝ} (c : Constants)
    (P : CoefficientSeries) {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hV : ∀ i, modeSourceNorm s 1 (H i) < (∞ : ℝ≥0∞))
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (p : Space3 × AuxiliaryModeGraph Q) {b : ℝ≥0∞} (hbfin : b < (∞ : ℝ≥0∞))
    (hb : ∀ i, modeSourceNorm s 1 (affineCarrierValues s
      (fun i => physicalTranslateModes Q p.1 (H i)) p.2 i) ≤ b)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * b) < (r : ℝ≥0∞)) :
    ContDiffAt ℝ (∞ : ℕ∞ω)
      (translatedPeriodicUpdate s c (fun j => coordinateTaylorCoefficient (P j)) H W) p := by
  obtain ⟨H', W', hsH, hsW, hD, wD⟩ := smoothTranslatedSources Q hH hW hV hW₁ hW₂ hmV hmW₁ hmW₂
  let h (v : Space3 × AuxiliaryModeGraph Q) := fun i => H' v.1 i + affineValueCorrectionCLM Q i v.2
  let w (v : Space3 × AuxiliaryModeGraph Q) := fun i => W' v.1 i + affineRateCorrectionCLM Q i v.2
  have hh : ContDiff ℝ (∞ : ℕ∞ω) h := contDiff_pi.mpr fun i =>
    (((ContinuousLinearMap.proj i : (ValueIndex → HarmonicLp 1) →L[ℝ] HarmonicLp 1).contDiff.comp
      hsH).comp contDiff_fst).add (((affineValueCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp contDiff_snd)
  have hw : ContDiff ℝ (∞ : ℕ∞ω) w := contDiff_pi.mpr fun i =>
    (((ContinuousLinearMap.proj i : (RateIndex → RateSource) →L[ℝ] RateSource).contDiff.comp
      hsW).comp contDiff_fst).add (((affineRateCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp contDiff_snd)
  have hRep (v : Space3 × AuxiliaryModeGraph Q) := affineValueSource_density s (H' v.1) (hD v.1) v.2
  have wRep (v : Space3 × AuxiliaryModeGraph Q) := affineRateSource_density s (W' v.1) (wD v.1) v.2
  have hPoint := withinCoefficientBall (h p) _ (hRep p) hb hbfin ht
  refine (contDiffAt_sourceUpdate s c P hr hR hh hw hPoint).congr_of_eventuallyEq ?_
  filter_upwards [(coefficientBall_open hh.continuous s r).mem_nhds hPoint] with v hv
  exact translatedPeriodicUpdate_matches s c P hr hR H W v _ _ (hRep v) (wRep v) hv

theorem modeSourceNorm_physicalTranslation (s : ℕ) (p : ℝ≥0∞) (Q : ℝ) (x : Space3)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (physicalTranslateModes Q x f) = modeSourceNorm s p f := by
  unfold modeSourceNorm
  apply tsum_congr
  intro l
  have hm : Measurable (physicalTranslateModes Q x f l) := by
    unfold physicalTranslateModes cis
    exact (Complex.continuous_exp.measurable.comp (by fun_prop)).mul (hf l)
  apply eLpNorm_congr_norm_ae (weightedMode_measurable hm.aestronglyMeasurable)
    (weightedMode_measurable (hf l).aestronglyMeasurable)
  exact .of_forall fun k => by
    simp only [weightedMode, physicalTranslateModes, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The translated developed residual is smooth once its mode inputs have
all the moments and satisfy the same strict coefficient bound. -/
theorem contDiff_translatedDevelopedResidual {s : ℕ} {Q : ℝ} (c : Constants)
    (P : CoefficientSeries) {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    {b : ℝ≥0∞} (hbfin : b < (∞ : ℝ≥0∞)) (hV : ∀ i, modeSourceNorm s 1 (H i) ≤ b)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * b) < (r : ℝ≥0∞))
    (old : AuxiliaryModeGraph Q)
    (hOld : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity s (old j) l =ᵐ[volume]
        residualInverseModes c Q (rateValueModes c a H W) (fun i j => rateFluxModes a H W (j,i)) j l) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (old j)) := by
  let a := fun j => coordinateTaylorCoefficient (P j)
  obtain ⟨h, w, hh, hw, hD, wD⟩ := smoothTranslatedSources Q hH hW
    (fun i => (hV i).trans_lt hbfin) hW₁ hW₂ hmV hmW₁ hmW₂
  have hPoint (x : Space3) := withinCoefficientBall (h x) _ (hD x)
    (fun i => (modeSourceNorm_physicalTranslation s 1 Q x (hH i)).trans_le (hV i)) hbfin ht
  have hEq (x : Space3) : sourceUpdate (Q := Q) s c P (h x) (w x) =
      fun j => physicalTranslateModeGraph s x (old j) := by
    funext j
    apply modeGraph_eq_of_density_ae s
    intro l
    refine (sourceUpdate_density s c P hr hR (h x) (w x) (hPoint x) (hD x) (wD x) j l).trans ?_
    rw [← show (fun b => physicalTranslateModes Q x (rateValueModes c a H W b)) = _ from
      funext fun b => physicalTranslateModes_rateValue Q x c a H W b,
      ← show (fun i b => physicalTranslateModes Q x (rateFluxModes a H W (b,i))) = _ from
      funext fun i => funext fun b => physicalTranslateModes_rateFlux Q x a H W (b,i),
      ← physicalTranslateModes_residualInverse]
    refine EventuallyEq.trans ?_ (graphDensity_physicalTranslateModeGraph s x (old j) l).symm
    filter_upwards [hOld j l] with k hk
    simp only [physicalTranslateModes, hk, a]
  rw [← funext hEq, contDiff_iff_contDiffAt]
  exact fun x => contDiffAt_sourceUpdate s c P hr hR hh hw (hPoint x)

theorem contDiffAt_translatedReopenUpdate_of_parts {s : ℕ} {Q : ℝ} (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (old : AuxiliaryModeGraph Q) (p : Space3 × AuxiliaryModeGraph Q)
    (hNew : ContDiffAt ℝ (∞ : ℕ∞ω) (translatedPeriodicUpdate s c a H W) p)
    (hOld : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (old j))) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (translatedReopenUpdate s c a H W old) p :=
  hNew.sub (hOld.contDiffAt.comp p contDiff_fst.contDiffAt)

end QG.Scalar.Geometry.AuxiliaryPrice
