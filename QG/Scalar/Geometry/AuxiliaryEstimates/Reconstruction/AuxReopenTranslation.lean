import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationSlope
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationIsometry

/-! Translation of the reopening equation, including the developed residual. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1400000

/-- The old residual is a translated term independent of the correction. -/
def translatedReopenUpdate {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (old : AuxiliaryModeGraph Q)
    (p : Space3 × AuxiliaryModeGraph Q) : AuxiliaryModeGraph Q :=
  translatedPeriodicUpdate (Q := Q) s c a H W p - fun j => physicalTranslateModeGraph s p.1 (old j)

/-- Translating both the current and old profiles preserves the subtracted
fixed-point equation in the complete graph. -/
theorem translatedReopenUpdate_fixedPoint {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H H₀ : ValueIndex → ModeDensity) (W W₀ : RateIndex → ModeDensity)
    (z old : AuxiliaryModeGraph Q)
    (hOld : ∀ j l, graphDensity s (old j) l =ᵐ[volume]
      residualInverseModes c Q (rateValueModes c a H₀ W₀) (fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z - rateValueModes c a H₀ W₀)
      (periodicResidualFlux s a H W z - fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (x : Space3)
    (hCost : let z' := fun j => physicalTranslateModeGraph s x (z j)
      let H' := fun i => physicalTranslateModes Q x (H i)
      let W' := fun i => physicalTranslateModes Q x (W i)
      ∀ j, auxModeCost s Q (residualInverseModes c Q (periodicResidualValue c s a H' W' z')
        (periodicResidualFlux s a H' W' z') j) < (∞ : ℝ≥0∞)) :
    let z' := fun j => physicalTranslateModeGraph s x (z j)
    translatedReopenUpdate s c a H W old (x, z') = z' := by
  intro z'
  let H' := fun i => physicalTranslateModes Q x (H i)
  let W' := fun i => physicalTranslateModes Q x (W i)
  let G := periodicResidualValue c s a H W z
  let F := periodicResidualFlux s a H W z
  let G' := periodicResidualValue c s a H' W' z'
  let F' := periodicResidualFlux s a H' W' z'
  let G₀ := rateValueModes c a H₀ W₀
  let F₀ : FluxModes := fun i j => rateFluxModes a H₀ W₀ (j,i)
  have hc : ∀ j, auxModeCost s Q (residualInverseModes c Q G' F' j) < (∞ : ℝ≥0∞) := hCost
  have hUpdate : translatedPeriodicUpdate (Q := Q) s c a H W (x, z') = residualInverseGraph c G' F' hc :=
    dite_eq_left hc
  obtain ⟨hG, hF⟩ := physicalTranslate_periodicResidual c x a H W z
  change (fun j => physicalTranslateModes Q x (G j)) = G' at hG
  change (fun i j => physicalTranslateModes Q x (F i j)) = F' at hF
  unfold translatedReopenUpdate
  rw [hUpdate]
  funext j
  apply modeGraph_eq_of_density_ae s
  intro l
  have hres : physicalTranslateModes Q x (residualInverseModes c Q G F j) =
      residualInverseModes c Q G' F' j := by
    rw [physicalTranslateModes_residualInverse, hG, hF]
  have hd : graphDensity s (z j) l =ᵐ[volume]
      (residualInverseModes c Q G F - residualInverseModes c Q G₀ F₀) j l := by
    rw [residualInverseModes_sub]
    exact h j l
  change graphDensity s ((residualInverseGraph c G' F' hc) j - physicalTranslateModeGraph s x (old j)) l
    =ᵐ[volume] graphDensity s (physicalTranslateModeGraph s x (z j)) l
  filter_upwards [graphDensity_sub s ((residualInverseGraph c G' F' hc) j)
    (physicalTranslateModeGraph s x (old j)) l, graphDensity_graphOfPrice (hc j) l,
    graphDensity_physicalTranslateModeGraph s x (old j) l,
    graphDensity_physicalTranslateModeGraph s x (z j) l, hd, hOld j l] with k hD hNew hOT hZT hZ hO
  have hNew' : graphDensity s ((residualInverseGraph c G' F' hc) j) l k =
      physicalTranslateModes Q x (residualInverseModes c Q G F j) l k := by
    rw [hres]
    exact hNew
  rw [hD, hNew', hOT, hZT]
  simp only [Pi.sub_apply] at hZ ⊢
  simp only [physicalTranslateModes, hZ, hO, mul_sub, G₀, F₀]

/-- Subtracting the old translated residual leaves the same Lipschitz
constant on the correction ball. -/
theorem translatedReopenUpdate_lipschitzOn {Q ρ : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (old : AuxiliaryModeGraph Q)
    (x : Space3) {q : ℝ≥0}
    (hLip : LipschitzOnWith q (fun z => translatedPeriodicUpdate (Q := Q) s c a H W (x, z))
      (Metric.closedBall (0 : AuxiliaryModeGraph Q) ρ)) :
    LipschitzOnWith q (fun z => translatedReopenUpdate s c a H W old (x, z))
      (Metric.closedBall (0 : AuxiliaryModeGraph Q) ρ) := by
  intro u hu v hv
  simpa only [translatedReopenUpdate, edist_eq_enorm_sub, sub_sub_sub_cancel_right] using hLip hu hv

/-- Once the translated update is smooth in the original norm, its
translated fixed point gives all physical spatial derivatives. -/
theorem reconstructedAux_smooth_of_translatedReopenUpdate {s : ℕ} {Q ρ : ℝ} {q : ℝ≥0}
    (c : Constants) {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < (∞ : ℝ≥0∞))
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H H₀ : ValueIndex → ModeDensity} {W W₀ : RateIndex → ModeDensity} {h₀ w₀ : ℝ≥0∞}
    (hH : ∀ j l, Measurable (H j l)) (hW : ∀ j l, Measurable (W j l))
    (h₀f : h₀ < (∞ : ℝ≥0∞)) (w₀f : w₀ < (∞ : ℝ≥0∞))
    (hFree : ∀ i, modeSourceNorm s 1 (H i) ≤ h₀)
    (wFree₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w₀) (wFree₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w₀)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h₀ ρ ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h₀ ρ) ≤ (r : ℝ≥0∞))
    (hSlope : periodicResidualSlope c s K (periodicValueBall h₀ ρ) (periodicRateBall w₀ ρ) ≤ (q : ℝ≥0∞))
    (hq : q < 1) (z old : AuxiliaryModeGraph Q) (hz : ‖z‖ < ρ)
    (hOld : ∀ j l, graphDensity s (old j) l =ᵐ[volume]
      residualInverseModes c Q (rateValueModes c a H₀ W₀) (fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z - rateValueModes c a H₀ W₀)
      (periodicResidualFlux s a H W z - fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (hUpdate : ∀ x : Space3,
      ContDiffAt ℝ (∞ : ℕ∞ω) (translatedReopenUpdate s c a H W old)
        (x, fun j => physicalTranslateModeGraph s x (z j))) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f := by
  let Z (x : Space3) : AuxiliaryModeGraph Q := fun j => physicalTranslateModeGraph s x (z j)
  have hz' (x : Space3) : ‖Z x‖ < ρ := by
    change ‖fun j => physicalTranslateModeGraph s x (z j)‖ < ρ
    rwa [norm_physicalTranslateAuxiliaryModeGraph]
  have hb (x : Space3) := translatedPeriodicUpdate_ball_bounds (Q := Q) c hK ha hH hW h₀f w₀f
    hFree wFree₁ wFree₂ hEval hTaylor hSlope x
  have hZc : Continuous Z := continuous_pi fun j => continuous_physicalTranslateModeGraph s (z j)
  have hFix (x : Space3) : translatedReopenUpdate s c a H W old (x, Z x) = Z x :=
    translatedReopenUpdate_fixedPoint s c a H H₀ W W₀ z old hOld h x ((hb x).2 (Z x) (hz' x).le)
  have hZ : ContDiff ℝ (∞ : ℕ∞ω) Z := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hSubset : Metric.ball (Z x) (ρ - ‖Z x‖) ⊆ Metric.closedBall 0 ρ := by
      intro y hy
      rw [Metric.mem_closedBall]
      calc
        dist y 0 ≤ dist y (Z x) + dist (Z x) 0 := dist_triangle _ _ _
        _ ≤ ρ := by rw [dist_zero_right]; linarith [Metric.mem_ball.mp hy]
    have hLip := (translatedReopenUpdate_lipschitzOn s c a H W old x (hb x).1).mono hSubset
    exact contDiffAt_of_localContractingFixedPoint (by simp) hq (sub_pos.mpr (hz' x)) (hUpdate x)
      hLip hZc.continuousAt (.of_forall hFix)
  exact reconstructedAux_smooth_of_translationOrbit z hZ

/-- The degenerate correction ball has the smooth zero solution. -/
theorem reconstructedAux_smooth_of_zero_price {Q : ℝ} {s : ℕ} (z : AuxiliaryModeGraph Q)
    (hz : ‖z‖ ≤ 0) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f := by
  have he : z = 0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg z))
  subst z
  apply reconstructedAux_smooth_of_translationOrbit
  simp only [Pi.zero_apply, physicalTranslateModeGraph_zero]
  change ContDiff ℝ (∞ : ℕ∞ω) (fun _ : Space3 => (0 : AuxiliaryModeGraph Q))
  exact contDiff_const

end QG.Scalar.Geometry.AuxiliaryPrice
