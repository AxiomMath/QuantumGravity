import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxImplicitContraction
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationContinuity
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationFixedPoint
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialAction

/-! Smooth dependence of the Fourier update in a fixed priced graph
implies all spatial derivatives of the same reconstructed witness. -/

noncomputable section
open Filter MeasureTheory
open scoped NNReal Topology ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 900000

theorem modeGraph_eq_of_density_ae {Q : ℝ} (s : ℕ) {z z' : ModeGraph Q}
    (h : ∀ l, graphDensity s z l =ᵐ[volume] graphDensity s z' l) : z = z' := by
  apply sub_eq_zero.mp
  have hcost : auxModeCost s Q (graphDensity s (z - z')) = auxModeCost s Q 0 := by
    apply auxModeCost_congr_ae
    intro l
    filter_upwards [graphDensity_sub s z z' l, h l] with k hD hk
    simpa only [hk, sub_self, Pi.zero_apply] using hD
  have hzero : auxModeCost s Q 0 = 0 := by
    have hv (l : ℤ) : weightedMode s (0 : ModeDensity) l = 0 := by
      funext k
      simp only [weightedMode, Pi.zero_apply, mul_zero]
    have hd (i : Axis) (l : ℤ) : graphDerivative Q s (0 : ModeDensity) i l = 0 := by
      funext k
      simp only [graphDerivative, hv, Pi.zero_apply, mul_zero]
    change (∑' (l : ℤ), (eLpNorm (weightedMode s (0 : ModeDensity) l) 1 volume + ∑ i : Axis,
      (eLpNorm (graphDerivative Q s (0 : ModeDensity) i l) 1 volume +
        eLpNorm (graphDerivative Q s (0 : ModeDensity) i l) 2 volume))) = _
    simp only [hv, hd, eLpNorm_zero, add_zero, Finset.sum_const_zero, tsum_zero]
  have he := (enorm_le_auxModeCost_graphDensity s (z - z')).trans_eq (hcost.trans hzero)
  have hz : ‖z - z'‖ₑ = 0 := le_antisymm he bot_le
  rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at hz
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

/-- The update at translated inputs, as a graph map where the Fourier
load has finite price. -/
def translatedPeriodicUpdate {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity)
    (p : Space3 × AuxiliaryModeGraph Q) : AuxiliaryModeGraph Q :=
  let G := periodicResidualValue c s a (fun i => physicalTranslateModes Q p.1 (H i))
    (fun i => physicalTranslateModes Q p.1 (W i)) p.2
  let F := periodicResidualFlux s a (fun i => physicalTranslateModes Q p.1 (H i))
    (fun i => physicalTranslateModes Q p.1 (W i)) p.2
  if h : ∀ j, auxModeCost s Q (residualInverseModes c Q G F j) < (∞ : ℝ≥0∞) then
    residualInverseGraph c G F h
  else 0

/-- A translated modal fixed point is an actual fixed point of the
translated update in the original complete graph. -/
theorem translatedPeriodicUpdate_fixedPoint {Q : ℝ} (s : ℕ) (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l) (x : Space3) :
    let z' := fun j => physicalTranslateModeGraph s x (z j)
    translatedPeriodicUpdate (Q := Q) s c a H W (x, z') = z' := by
  intro z'
  let G := periodicResidualValue c s a (fun i => physicalTranslateModes Q x (H i))
    (fun i => physicalTranslateModes Q x (W i)) z'
  let F := periodicResidualFlux s a (fun i => physicalTranslateModes Q x (H i))
    (fun i => physicalTranslateModes Q x (W i)) z'
  have he : ∀ j l, graphDensity s (z' j) l =ᵐ[volume] residualInverseModes c Q G F j l :=
    physicalTranslate_fixedPoint c x a H W z h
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

/-- A smooth orbit in the modal graph gives smooth physical fields at each
fixed phase by bounded Fourier evaluation at the spatial origin. -/
theorem reconstructedAux_smooth_of_translationOrbit {s : ℕ} {Q : ℝ} (z : AuxiliaryModeGraph Q)
    (hZ : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (z j))) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f := by
  intro t f hf
  obtain ⟨j, rfl⟩ := mem_auxFields_iff.mp hf
  have hzj : ContDiff ℝ (∞ : ℕ∞ω) (fun x => physicalTranslateModeGraph s x (z j)) := (contDiff_apply ℝ (ModeGraph Q) j).comp hZ
  refine (contDiff_all_iff_nat.mpr fun n => ?_) (⊤ : ℕ∞)
  exact reconstructedAux_contDiff_of_translatedGraph z j (fun x => physicalTranslateModeGraph s x (z j))
    (hzj.of_le (by simp)) (fun x l => graphDensity_physicalTranslateModeGraph s x (z j) l)

/-- A smooth locally contracting translated update preserves smoothness of
the translation orbit in the original complete modal graph. -/
theorem contDiff_physicalTranslateAuxiliaryModeGraph_of_translatedPeriodicUpdate {s : ℕ} {Q : ℝ}
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l)
    (hUpdate : ∀ x,
      let z' := fun j => physicalTranslateModeGraph s x (z j)
      ContDiffAt ℝ (∞ : ℕ∞ω) (translatedPeriodicUpdate (Q := Q) s c a H W) (x, z') ∧
        ∃ q : ℝ≥0, ∃ r : ℝ, q < 1 ∧ 0 < r ∧
          LipschitzOnWith q (fun y => translatedPeriodicUpdate (Q := Q) s c a H W (x, y))
            (Metric.ball z' r)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph s x (z j)) := by
  let Z (x : Space3) : AuxiliaryModeGraph Q := fun j => physicalTranslateModeGraph s x (z j)
  have hZc : Continuous Z := continuous_pi fun j => continuous_physicalTranslateModeGraph s (z j)
  change ContDiff ℝ (∞ : ℕ∞ω) Z
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨hs, q, r, hq, hr, hLip⟩ := hUpdate x
  exact contDiffAt_of_localContractingFixedPoint (by simp) hq hr hs hLip hZc.continuousAt
    (.of_forall fun p => translatedPeriodicUpdate_fixedPoint s c a H W z h p)

/-- The implicit graph argument requires smoothness of the update and its
local contraction on the original graph. Under those premises one witness
has every physical derivative, with no higher-order smallness hypothesis. -/
theorem reconstructedAux_smooth_of_translatedPeriodicUpdate {s : ℕ} {Q : ℝ}
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (z : AuxiliaryModeGraph Q)
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a H W z) (periodicResidualFlux s a H W z) j l)
    (hUpdate : ∀ x,
      let z' := fun j => physicalTranslateModeGraph s x (z j)
      ContDiffAt ℝ (∞ : ℕ∞ω) (translatedPeriodicUpdate (Q := Q) s c a H W) (x, z') ∧
        ∃ q : ℝ≥0, ∃ r : ℝ, q < 1 ∧ 0 < r ∧
          LipschitzOnWith q (fun y => translatedPeriodicUpdate (Q := Q) s c a H W (x, y))
            (Metric.ball z' r)) :
    ∀ (t : ℝ) (f : Function3), f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t) →
      ContDiff ℝ (∞ : ℕ∞ω) f :=
  reconstructedAux_smooth_of_translationOrbit z
    (contDiff_physicalTranslateAuxiliaryModeGraph_of_translatedPeriodicUpdate c a H W z h hUpdate)

theorem zeroSource_stationary_of_smooth_compactWeak {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (hsmooth : ∀ f ∈ auxFields a, ContDiff ℝ (∞ : ℕ∞ω) f)
    (hDir : ∀ f ∈ auxFields a, Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
      (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume)
    (hm : ∀ x, (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x ∧
      (spatialBlock (liftMetric c y a x + (0 : Space3 → Tensor) x)).PosDef ∧
        (liftMetric c y a x + (0 : Space3 → Tensor) x).det < 0)
    (hf : Energy.finite c y 0 a)
    (hweak : ∀ v : Aux, QG.ScalarModel.variation v → QG.Scalar.Geometry.Dirichlet.weakVariation c y a v = 0) :
    Energy.Stationary c y 0 a := by
  have h := zeroSource_action_conditions_of_compact_weak hy
    (fun f hf => (hsmooth f hf).of_le (by simp)) (fun x => ⟨(hm x).1, (hm x).2.1⟩) hf hweak
  exact ⟨fun f hf => ⟨fun n => (hsmooth f hf).of_le (by simp), (hDir f hf).1, (hDir f hf).2.1⟩,
    fun f hf => (hDir f hf).2.2, hm, hf, h.1, h.2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
