import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeStationaryGraph
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenPhysicalSmooth

/-! Smoothness in the independent phase and spatial coordinates of the developed Newton correction. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

open private withinCoefficientBall from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth
open private strict_of_double_bound from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenPhysicalSmooth
open private smoothEnvelopeSources from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeStationaryGraph

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

/-- The translated developed residual is smooth once its mode inputs have
all the moments and satisfy the same strict coefficient bound. -/
theorem contDiff_envelopeDevelopedResidual {s : ℕ} {Q : ℝ} (c : Constants)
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
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (old j)) := by
  let a := fun j => coordinateTaylorCoefficient (P j)
  obtain ⟨h, w, hh, hw, hD, wD⟩ := smoothEnvelopeSources hH hW
    (fun i => (hV i).trans_lt hbfin) hW₁ hW₂ hmV hmW₁ hmW₂
  have hPoint (x : ℝ × Space3) := withinCoefficientBall (h x) _ (hD x)
    (fun i => (envelopeTranslateModes_norm x s 1 (hH i)).trans_le (hV i)) hbfin ht
  have hEq (x : ℝ × Space3) : sourceUpdate (Q := Q) s c P (h x) (w x) =
      fun j => envelopeTranslateModeGraph s x (old j) := by
    funext j
    apply modeGraph_eq_of_density_ae s
    intro l
    refine (sourceUpdate_density s c P hr hR (h x) (w x) (hPoint x) (hD x) (wD x) j l).trans ?_
    rw [← show (fun b => envelopeTranslateModes x (rateValueModes c a H W b)) = _ from
      funext fun b => envelopeTranslateModes_rateValue x c a H W b,
      ← show (fun i b => envelopeTranslateModes x (rateFluxModes a H W (b,i))) = _ from
      funext fun i => funext fun b => envelopeTranslateModes_rateFlux x a H W (b,i),
      ← envelopeTranslateModes_residualInverse]
    refine EventuallyEq.trans ?_ (graphDensity_envelopeTranslateModeGraph s x (old j) l).symm
    filter_upwards [hOld j l] with k hk
    simp only [envelopeTranslateModes, hk, a]
  rw [← funext hEq, contDiff_iff_contDiffAt]
  exact fun x => contDiffAt_sourceUpdate s c P hr hR hh hw (hPoint x)

/-- The old residual is a translated term independent of the correction. -/
def envelopeReopenUpdate {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (old : AuxiliaryModeGraph Q)
    (p : (ℝ × Space3) × AuxiliaryModeGraph Q) : AuxiliaryModeGraph Q :=
  envelopePeriodicUpdate (Q := Q) s c a H W p - fun j => envelopeTranslateModeGraph s p.1 (old j)

/-- Translating both the current and old profiles preserves the subtracted
fixed-point equation in the complete graph. -/
theorem envelopeReopenUpdate_fixedPoint {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H H₀ : ValueIndex → ModeDensity) (W W₀ : RateIndex → ModeDensity)
    (z old : AuxiliaryModeGraph Q)
    (hOld : ∀ j l, graphDensity s (old j) l =ᵐ[volume]
      residualInverseModes c Q (rateValueModes c a H₀ W₀) (fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z - rateValueModes c a H₀ W₀)
      (periodicResidualFlux s a H W z - fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (x : ℝ × Space3)
    (hCost : let z' := fun j => envelopeTranslateModeGraph s x (z j)
      let H' := fun i => envelopeTranslateModes x (H i)
      let W' := fun i => envelopeTranslateModes x (W i)
      ∀ j, auxModeCost s Q (residualInverseModes c Q (periodicResidualValue c s a H' W' z')
        (periodicResidualFlux s a H' W' z') j) < (∞ : ℝ≥0∞)) :
    let z' := fun j => envelopeTranslateModeGraph s x (z j)
    envelopeReopenUpdate s c a H W old (x, z') = z' := by
  intro z'
  let H' := fun i => envelopeTranslateModes x (H i)
  let W' := fun i => envelopeTranslateModes x (W i)
  let G := periodicResidualValue c s a H W z
  let F := periodicResidualFlux s a H W z
  let G' := periodicResidualValue c s a H' W' z'
  let F' := periodicResidualFlux s a H' W' z'
  let G₀ := rateValueModes c a H₀ W₀
  let F₀ : FluxModes := fun i j => rateFluxModes a H₀ W₀ (j,i)
  have hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G' F' j) < (∞ : ℝ≥0∞) := hCost
  have hUpdate : envelopePeriodicUpdate (Q := Q) s c a H W (x, z') = residualInverseGraph c G' F' hc :=
    dite_eq_left hc
  obtain ⟨hG, hF⟩ := envelopeTranslate_periodicResidual c x a H W z
  change (fun j => envelopeTranslateModes x (G j)) = G' at hG
  change (fun i j => envelopeTranslateModes x (F i j)) = F' at hF
  unfold envelopeReopenUpdate
  rw [hUpdate]
  funext j
  apply modeGraph_eq_of_density_ae s
  intro l
  have hres : envelopeTranslateModes x (residualInverseModes c Q G F j) =
      residualInverseModes c Q G' F' j := by
    rw [envelopeTranslateModes_residualInverse, hG, hF]
  have hd : graphDensity s (z j) l =ᵐ[volume]
      (residualInverseModes c Q G F - residualInverseModes c Q G₀ F₀) j l := by
    rw [residualInverseModes_sub]
    exact h j l
  change graphDensity s ((residualInverseGraph c G' F' hc) j - envelopeTranslateModeGraph s x (old j)) l
    =ᵐ[volume] graphDensity s (envelopeTranslateModeGraph s x (z j)) l
  filter_upwards [graphDensity_sub s ((residualInverseGraph c G' F' hc) j)
    (envelopeTranslateModeGraph s x (old j)) l, graphDensity_graphOfPrice (hc j) l,
    graphDensity_envelopeTranslateModeGraph s x (old j) l,
    graphDensity_envelopeTranslateModeGraph s x (z j) l, hd, hOld j l] with k hD hNew hOT hZT hZ hO
  have hNew' : graphDensity s ((residualInverseGraph c G' F' hc) j) l k =
      envelopeTranslateModes x (residualInverseModes c Q G F j) l k := by
    rw [hres]
    exact hNew
  rw [hD, hNew', hOT, hZT]
  simp only [Pi.sub_apply] at hZ ⊢
  simp only [envelopeTranslateModes, hZ, hO, mul_sub, G₀, F₀]

theorem reopenedAux_envelopeOrbit_smooth_of_sourceMoments {s : ℕ} {Q ρ : ℝ} {q : ℝ≥0}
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
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph s x (z j)) := by
  let a := fun j => coordinateTaylorCoefficient (P j)
  let Z (x : ℝ × Space3) : AuxiliaryModeGraph Q := fun j => envelopeTranslateModeGraph s x (z j)
  have ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) < (r : ℝ≥0∞) := by
    apply strict_of_double_bound hr
    simpa only [← mul_assoc] using hTaylor
  have hbfin : periodicValueBall h₀ ρ < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.mpr ⟨h₀f, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have ht₀ : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h₀) < (r : ℝ≥0∞) :=
    (mul_le_mul_right (mul_le_mul_right (le_add_of_nonneg_right bot_le : h₀ ≤ periodicValueBall h₀ ρ) _) _).trans_lt ht
  have hOldSmooth := contDiff_envelopeDevelopedResidual c P hr hR hH₀ hW₀ h₀f hV₀
    (fun i => (w₀₁ i).trans_lt w₀f) (fun i => (w₀₂ i).trans_lt w₀f) hmV₀ hmW₀₁ hmW₀₂ ht₀ old hOld
  have hZc : Continuous Z := continuous_pi fun j => continuous_envelopeTranslateModeGraph s (z j)
  have hZnorm (x : ℝ × Space3) : ‖Z x‖ = ‖z‖ :=
    norm_envelopeTranslateAuxiliaryModeGraph s x z
  have hBounds (x : ℝ × Space3) := envelopePeriodicUpdate_ball_bounds (Q := Q) c hK ha hH hW
    h₀f w₀f hV w₁ w₂ hEval hTaylor hSlope x
  have hFixed (x : ℝ × Space3) : envelopeReopenUpdate s c a H W old (x,Z x) = Z x :=
    envelopeReopenUpdate_fixedPoint s c a H H₀ W W₀ z old hOld h x
      ((hBounds x).2 (Z x) ((hZnorm x).trans_le hz.le))
  change ContDiff ℝ (∞ : ℕ∞ω) Z
  rw [contDiff_iff_contDiffAt]
  intro x
  have hValue (i : ValueIndex) : modeSourceNorm s 1 (affineCarrierValues s
      (fun i => envelopeTranslateModes x (H i)) (Z x) i) ≤ periodicValueBall h₀ ρ := by
    refine (affineCarrierValues_bound (Z x) i).trans (add_le_add ?_ (mul_le_mul_right ?_ _))
    · rw [envelopeTranslateModes_norm x s 1 (hH i)]
      exact hV i
    · rw [← ofReal_norm,hZnorm]
      exact ENNReal.ofReal_le_ofReal hz.le
  have hNew := contDiffAt_envelopePeriodicUpdate_of_sourceMoments c P hr hR hH hW
    (fun i => (hV i).trans_lt h₀f) (fun i => (w₁ i).trans_lt w₀f) (fun i => (w₂ i).trans_lt w₀f)
    hmV hmW₁ hmW₂ (x,Z x) hbfin hValue ht
  have hUpdate : ContDiffAt ℝ (∞ : ℕ∞ω) (envelopeReopenUpdate s c a H W old) (x,Z x) :=
    hNew.sub (hOldSmooth.contDiffAt.comp (x,Z x) contDiff_fst.contDiffAt)
  have hLip : LipschitzOnWith q (fun y => envelopeReopenUpdate s c a H W old (x,y))
      (closedBall 0 ρ) := by
    intro u hu v hv
    simpa only [envelopeReopenUpdate,edist_eq_enorm_sub,sub_sub_sub_cancel_right] using (hBounds x).1 hu hv
  refine contDiffAt_of_localContractingFixedPoint (by simp) hq (sub_pos.mpr ((hZnorm x).trans_lt hz))
    hUpdate (hLip.mono ?_) hZc.continuousAt (.of_forall hFixed)
  intro y hy
  have hdist := mem_ball.mp hy
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_insert' y (Z x)).trans (by rw [dist_eq_norm] at hdist; linarith)

end QG.Scalar.Geometry.AuxiliaryPrice
