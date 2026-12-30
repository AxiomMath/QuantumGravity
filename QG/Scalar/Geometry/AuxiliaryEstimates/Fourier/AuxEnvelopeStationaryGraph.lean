import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationIsometry
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationFixedPoint
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationContinuity
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationaryGraph

/-! Smooth translations of the original stationary graph in the independent
phase and ordinary spatial coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

open private withinCoefficientBall coefficientBall_open from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth

set_option maxHeartbeats 2000000

private theorem envelopeTranslateModes_measurable' (x : ℝ × Space3) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (envelopeTranslateModes x f l) := by
  have h : Continuous (fun k : Space3 => cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ)) := by
    unfold cis
    fun_prop
  exact h.measurable.mul (hf l)

theorem envelopeTranslateModes_norm (x : ℝ × Space3) (s : ℕ) (p : ℝ≥0∞)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (envelopeTranslateModes x f) = modeSourceNorm s p f := by
  unfold modeSourceNorm
  apply tsum_congr
  intro l
  apply eLpNorm_congr_norm_ae
    (weightedMode_measurable (envelopeTranslateModes_measurable' x hf l).aestronglyMeasurable)
    (weightedMode_measurable (hf l).aestronglyMeasurable)
  exact .of_forall fun k => by
    simp only [weightedMode, envelopeTranslateModes, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The update at translated inputs, as a graph map where the Fourier
load has finite price. -/
def envelopePeriodicUpdate {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (p : (ℝ × Space3) × AuxiliaryModeGraph Q) : AuxiliaryModeGraph Q :=
  let G := periodicResidualValue c s a (fun i => envelopeTranslateModes p.1 (H i))
    (fun i => envelopeTranslateModes p.1 (W i)) p.2
  let F := periodicResidualFlux s a (fun i => envelopeTranslateModes p.1 (H i))
    (fun i => envelopeTranslateModes p.1 (W i)) p.2
  if h : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞) then
    residualInverseGraph c G F h
  else 0

/-- A translated modal fixed point is an actual fixed point of the
translated update in the original complete graph. -/
theorem envelopePeriodicUpdate_fixedPoint {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) (x : ℝ × Space3) :
    let z' := fun j => envelopeTranslateModeGraph s x (z j)
    envelopePeriodicUpdate (Q := Q) s c a H W (x, z') = z' := by
  intro z'
  let G := periodicResidualValue c s a (fun i => envelopeTranslateModes x (H i))
    (fun i => envelopeTranslateModes x (W i)) z'
  let F := periodicResidualFlux s a (fun i => envelopeTranslateModes x (H i))
    (fun i => envelopeTranslateModes x (W i)) z'
  have he : ∀ j l, graphDensity s (z' j) l =ᵐ[volume] residualInverseModes c Q G F j l :=
    envelopeTranslate_fixedPoint c x a H W z h
  have hc (j : AuxiliarySlot) : auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞) := by
    rw [← auxModeCost_congr_ae (he j)]
    exact (auxModeCost_graphDensity_le s (z' j)).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  change (if h : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞) then
    residualInverseGraph c G F h else 0) = z'
  rw [dite_eq_left hc]
  funext j
  apply modeGraph_eq_of_density_ae s
  intro l
  exact (graphDensity_graphOfPrice (hc j) l).trans (he j l).symm

/-- A smooth locally contracting translated update preserves smoothness of
the translation orbit in the original complete modal graph. -/
theorem contDiff_envelopeTranslateAuxiliaryModeGraph_of_envelopePeriodicUpdate {s : ℕ} {Q : ℝ}
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l)
    (hUpdate : ∀ x,
      let z' := fun j => envelopeTranslateModeGraph s x (z j)
      ContDiffAt ℝ (∞ : ℕ∞ω) (envelopePeriodicUpdate (Q := Q) s c a H W) (x, z') ∧
        ∃ q : ℝ≥0, ∃ r : ℝ, q < 1 ∧ 0 < r ∧
          LipschitzOnWith q (fun y => envelopePeriodicUpdate (Q := Q) s c a H W (x, y))
            (Metric.ball z' r)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (z j)) := by
  let Z (x : ℝ × Space3) : AuxiliaryModeGraph Q := fun j => envelopeTranslateModeGraph s x (z j)
  have hZc : Continuous Z := continuous_pi fun j => continuous_envelopeTranslateModeGraph s (z j)
  change ContDiff ℝ (∞ : ℕ∞ω) Z
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨hs, q, r, hq, hr, hLip⟩ := hUpdate x
  exact contDiffAt_of_localContractingFixedPoint (by simp) hq hr hs hLip hZc.continuousAt
    (.of_forall fun p => envelopePeriodicUpdate_fixedPoint s c a H W z h p)

private theorem smoothEnvelopeSources {s : ℕ}
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hV : ∀ i, modeSourceNorm s 1 (H i) < (∞ : ℝ≥0∞))
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞)) :
    ∃ h : (ℝ × Space3) → ValueIndex → HarmonicLp 1, ∃ w : (ℝ × Space3) → RateIndex → RateSource,
      ContDiff ℝ (∞ : ℕ∞ω) h ∧ ContDiff ℝ (∞ : ℕ∞ω) w ∧
      (∀ x i l, sourceDensity s (h x i) l =ᵐ[volume] envelopeTranslateModes x (H i) l) ∧
      (∀ x i l, intersectionDensity s (w x i) l =ᵐ[volume] envelopeTranslateModes x (W i) l) := by
  choose h hh hd using fun i => sourceEnvelopeTranslation_exists (hH i) (hV i) (hmV i)
  choose w hw wd using fun i => contDiff_rateEnvelopeTranslation (hW i) (hW₁ i) (hW₂ i) (hmW₁ i) (hmW₂ i)
  exact ⟨fun x i => h i x, fun x i => w i x, contDiff_pi.mpr hh, contDiff_pi.mpr hw,
    fun x i => hd i x, fun x i => wd i x⟩

private theorem envelopePeriodicUpdate_matches {Q : ℝ} (s : ℕ) (c : Constants) (P : CoefficientSeries)
    {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (p : (ℝ × Space3) × AuxiliaryModeGraph Q) (h : ValueIndex → HarmonicLp 1) (w : RateIndex → RateSource)
    (hD : ∀ i l, sourceDensity s (h i) l =ᵐ[volume]
      affineCarrierValues s (fun i => envelopeTranslateModes p.1 (H i)) p.2 i l)
    (wD : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume]
      affineCarrierRates s (fun i => envelopeTranslateModes p.1 (W i)) p.2 i l)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h‖ₑ) < (r : ℝ≥0∞)) :
    envelopePeriodicUpdate s c (fun j => coordinateTaylorCoefficient (P j)) H W p =
      sourceUpdate s c P h w := by
  let a := fun j => coordinateTaylorCoefficient (P j)
  let G := periodicResidualValue c s a (fun i => envelopeTranslateModes p.1 (H i))
    (fun i => envelopeTranslateModes p.1 (W i)) p.2
  let F := periodicResidualFlux s a (fun i => envelopeTranslateModes p.1 (H i))
    (fun i => envelopeTranslateModes p.1 (W i)) p.2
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
theorem contDiffAt_envelopePeriodicUpdate_of_sourceMoments {s : ℕ} {Q : ℝ} (c : Constants)
    (P : CoefficientSeries) {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hV : ∀ i, modeSourceNorm s 1 (H i) < (∞ : ℝ≥0∞))
    (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < (∞ : ℝ≥0∞))
    (hW₂ : ∀ i, modeSourceNorm s 2 (W i) < (∞ : ℝ≥0∞))
    (hmV : ∀ i n, sourceMoment s 1 envelopeFrequency (H i) n < (∞ : ℝ≥0∞))
    (hmW₁ : ∀ i n, sourceMoment s 1 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (hmW₂ : ∀ i n, sourceMoment s 2 envelopeFrequency (W i) n < (∞ : ℝ≥0∞))
    (p : (ℝ × Space3) × AuxiliaryModeGraph Q) {b : ℝ≥0∞} (hbfin : b < (∞ : ℝ≥0∞))
    (hb : ∀ i, modeSourceNorm s 1 (affineCarrierValues s
      (fun i => envelopeTranslateModes p.1 (H i)) p.2 i) ≤ b)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * b) < (r : ℝ≥0∞)) :
    ContDiffAt ℝ (∞ : ℕ∞ω)
      (envelopePeriodicUpdate s c (fun j => coordinateTaylorCoefficient (P j)) H W) p := by
  obtain ⟨H', W', hsH, hsW, hD, wD⟩ := smoothEnvelopeSources hH hW hV hW₁ hW₂ hmV hmW₁ hmW₂
  let h (v : (ℝ × Space3) × AuxiliaryModeGraph Q) := fun i => H' v.1 i + affineValueCorrectionCLM Q i v.2
  let w (v : (ℝ × Space3) × AuxiliaryModeGraph Q) := fun i => W' v.1 i + affineRateCorrectionCLM Q i v.2
  have hh : ContDiff ℝ (∞ : ℕ∞ω) h := contDiff_pi.mpr fun i =>
    (((ContinuousLinearMap.proj i : (ValueIndex → HarmonicLp 1) →L[ℝ] HarmonicLp 1).contDiff.comp
      hsH).comp contDiff_fst).add (((affineValueCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp contDiff_snd)
  have hw : ContDiff ℝ (∞ : ℕ∞ω) w := contDiff_pi.mpr fun i =>
    (((ContinuousLinearMap.proj i : (RateIndex → RateSource) →L[ℝ] RateSource).contDiff.comp
      hsW).comp contDiff_fst).add (((affineRateCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp contDiff_snd)
  have hRep (v : (ℝ × Space3) × AuxiliaryModeGraph Q) := affineValueSource_density s (H' v.1) (hD v.1) v.2
  have wRep (v : (ℝ × Space3) × AuxiliaryModeGraph Q) := affineRateSource_density s (W' v.1) (wD v.1) v.2
  have hPoint := withinCoefficientBall (h p) _ (hRep p) hb hbfin ht
  refine (contDiffAt_sourceUpdate s c P hr hR hh hw hPoint).congr_of_eventuallyEq ?_
  filter_upwards [(coefficientBall_open hh.continuous s r).mem_nhds hPoint] with v hv
  exact envelopePeriodicUpdate_matches s c P hr hR H W v _ _ (hRep v) (wRep v) hv

/-- Uniform Lipschitz control of the translated update on the full modal
ball. Reality of the data is used for the real fixed point, while the
slope estimate holds on the entire graph where the implicit map acts. -/
theorem envelopePeriodicUpdate_ball_bounds {s : ℕ} {Q ρ : ℝ}
    (c : Constants) {q r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ⊤)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (h₀f : h₀ < ⊤) (w₀f : w₀ < ⊤)
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀) (wFree₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞))
    (x : ℝ × Space3) :
    LipschitzOnWith q (fun z => envelopePeriodicUpdate (Q := Q) s c a H W (x, z))
      (Metric.closedBall (0 : AuxiliaryModeGraph Q) ρ) ∧
    ∀ z : AuxiliaryModeGraph Q, ‖z‖ ≤ ρ → ∀ j,
      auxModeCost s Q (residualInverseModes c Q
        (periodicResidualValue c s a (fun i => envelopeTranslateModes x (H i))
          (fun i => envelopeTranslateModes x (W i)) z)
        (periodicResidualFlux s a (fun i => envelopeTranslateModes x (H i))
          (fun i => envelopeTranslateModes x (W i)) z) j) < ⊤ := by
  let H' (i : ValueIndex) := envelopeTranslateModes x (H i)
  let W' (i : RateIndex) := envelopeTranslateModes x (W i)
  let h := periodicValueBall h₀ ρ
  let w := periodicRateBall w₀ ρ
  let V := affineCarrierValues s H' (Q := Q)
  let R := affineCarrierRates s W' (Q := Q)
  let G := periodicResidualValue (Q := Q) c s a H' W'
  let F := periodicResidualFlux (Q := Q) s a H' W'
  have hH' (i : ValueIndex) := envelopeTranslateModes_measurable' x (hH i)
  have hW' (i : RateIndex) := envelopeTranslateModes_measurable' x (hW i)
  have hVm (z : AuxiliaryModeGraph Q) := affineCarrierValues_measurable (s := s) hH' z
  have hRm (z : AuxiliaryModeGraph Q) := affineCarrierRates_measurable (s := s) hW' z
  have hhf : h < ⊤ := ENNReal.add_lt_top.mpr ⟨h₀f,
    ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hwf : w < ⊤ := ENNReal.add_lt_top.mpr ⟨w₀f,
    ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hVb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (i : ValueIndex) :
      modeSourceNorm s 1 (V z i) ≤ h := by
    refine (affineCarrierValues_bound z i).trans (add_le_add ?_ (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
    rw [envelopeTranslateModes_norm x s 1 (hH i)]
    exact hFree i
  have hRb {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)
      (hb : ∀ i, modeSourceNorm s p (W i) ≤ w₀) (i : RateIndex) :
      modeSourceNorm s p (R z i) ≤ w := by
    refine (affineCarrierRates_bound z i hp).trans (add_le_add ?_ (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz) _))
    rw [envelopeTranslateModes_norm x s p (hW i)]
    exact hb i
  have hShort : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
    rwa [← mul_assoc]
  have hc {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) (j : AuxiliarySlot) :
      auxModeCost s Q (residualInverseModes c Q (G z) (F z) j) < ⊤ := by
    obtain ⟨h₁, h₂, hInf, hF₁, hF₂⟩ := rateResidualBudgets c ha (hVm z) (hRm z)
      (hVb hz) hhf hEval hShort (hRb hz (Or.inl rfl) wFree₁) (hRb hz (Or.inr rfl) wFree₂)
    refine (residualInverseCost (rateValueModes_measurable c a (hVm z) (hRm z))
      (fun i j => rateFluxModes_measurable a (hVm z) (hRm z) (j,i)) h₁ h₂ hInf hF₁ hF₂ j).trans_lt ?_
    have hKh := ENNReal.mul_lt_top hK hhf
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (residualValueInverseConstant_lt_top c)
        (ENNReal.mul_lt_top (valueResidualConstant_lt_top c s hKh) (ENNReal.mul_lt_top hwf hwf)),
      ENNReal.mul_lt_top (residualFluxInverseConstant_lt_top c)
        (ENNReal.mul_lt_top (fluxResidualConstant_lt_top s) (ENNReal.mul_lt_top hKh hwf))⟩
  have hT {z : AuxiliaryModeGraph Q} (hz : ‖z‖ ≤ ρ) :
      envelopePeriodicUpdate s c a H W (x, z) = residualInverseGraph c (G z) (F z) (hc hz) :=
    dite_eq_left (hc hz)
  refine ⟨?_, fun z hz => hc hz⟩
  intro z hz z' hz'
  have hz₀ : ‖z‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hz₀' : ‖z'‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz'
  dsimp only
  rw [hT hz₀, hT hz₀', edist_eq_enorm_sub, edist_eq_enorm_sub]
  apply residualInverseGraph_sub_norm_le c (hc hz₀) (hc hz₀')
    (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)
  intro j
  let D := ‖z - z'‖ₑ
  refine (residualInverseDifference_cost c ha (hVm z) (hVm z') (hRm z) (hRm z')
    (hVb hz₀) (hVb hz₀') (affineCarrierValues_sub_bound H' z z') hhf hK hwf hEval hTaylor
    (hRb hz₀ (Or.inl rfl) wFree₁) (hRb hz₀ (Or.inr rfl) wFree₂)
    (hRb hz₀' (Or.inl rfl) wFree₁) (hRb hz₀' (Or.inr rfl) wFree₂)
    (fun i => affineCarrierRates_sub_bound W' z z' i (Or.inl rfl))
    (fun i => affineCarrierRates_sub_bound W' z z' i (Or.inr rfl)) j).trans ?_
  calc
    _ = periodicResidualSlope c s K h w * D := by
      unfold periodicResidualDifferenceSize periodicResidualSlope D
      ring
    _ ≤ _ := mul_le_mul_left hSlope D

/-- Smooth translation orbit of the original modal fixed point in the
same weighted graph in which it was constructed. -/
theorem initialAux_envelopeOrbit_smooth_of_sourceMoments {s : ℕ} {Q ρ : ℝ} (c : Constants)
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
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (z j)) := by
  apply contDiff_envelopeTranslateAuxiliaryModeGraph_of_envelopePeriodicUpdate c
    (fun j => coordinateTaylorCoefficient (P j)) H W z hGraph
  intro x
  let z' : AuxiliaryModeGraph Q := fun j => envelopeTranslateModeGraph s x (z j)
  have hnorm : ‖z'‖ = ‖z‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j => by
        rw [show ‖z' j‖ = ‖z j‖ from norm_envelopeTranslateModeGraph s x (z j)]
        exact norm_le_pi_norm z j
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z')).mpr fun j => by
        rw [← show ‖z' j‖ = ‖z j‖ from norm_envelopeTranslateModeGraph s x (z j)]
        exact norm_le_pi_norm z' j
  have hz' : ‖z'‖ < ρ := hnorm.trans_lt hz
  have hVf : periodicValueBall b ρ < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr
    ⟨hb, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hV' (i : ValueIndex) : modeSourceNorm s 1 (affineCarrierValues s
      (fun i => envelopeTranslateModes x (H i)) z' i) ≤ periodicValueBall b ρ := by
    refine (affineCarrierValues_bound z' i).trans (add_le_add ?_ (mul_le_mul_right ?_ _))
    · rw [envelopeTranslateModes_norm x s 1 (hH i)]
      exact hV i
    · simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hz'.le
  have hShort : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) < (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans_lt ?_
    rwa [← mul_assoc]
  refine ⟨contDiffAt_envelopePeriodicUpdate_of_sourceMoments c P hr hR hH hW
    (fun i => (hV i).trans_lt hb) (fun i => (hW₁ i).trans_lt hb) (fun i => (hW₂ i).trans_lt hb)
    hmV hmW₁ hmW₂ (x, z') hVf hV' hShort, q, ρ - ‖z'‖, hq, sub_pos.mpr hz', ?_⟩
  apply (envelopePeriodicUpdate_ball_bounds c hK ha hH hW hb hb hV hW₁ hW₂
    hEval hTaylor.le hSlope x).1.mono
  intro y hy
  have hdist := Metric.mem_ball.mp hy
  have hbound := norm_le_insert' y z'
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [dist_eq_norm] at hdist
  linarith

/-- Physical translation is the corresponding section of the independent
phase and spatial envelope orbit. -/
theorem contDiff_physicalOrbit_of_envelopeOrbit {s : ℕ} {Q : ℝ} {z : AuxiliaryModeGraph Q}
    (h : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (z j))) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (z j)) := by
  have hCoord : ContDiff ℝ (∞ : ℕ∞ω) (fun x : Space3 => x 2) := by
    change ContDiff ℝ (∞ : ℕ∞ω) ⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Axis))
    exact ContinuousLinearMap.contDiff _
  have he : (fun x j => physicalTranslateModeGraph s x (z j)) =
      (fun x j => envelopeTranslateModeGraph s x (z j)) ∘
        (fun x : Space3 => (Q * x 2,x)) := by
    funext x j
    apply modeGraph_eq_of_density_ae s
    intro l
    exact (graphDensity_physicalTranslateModeGraph s x (z j) l).trans
      (graphDensity_envelopeTranslateModeGraph s (Q*x 2,x) (z j) l).symm
  rw [he]
  exact h.comp ((contDiff_const.mul hCoord).prodMk contDiff_id)

end QG.Scalar.Geometry.AuxiliaryPrice
