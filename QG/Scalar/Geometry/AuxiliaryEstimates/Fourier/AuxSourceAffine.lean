import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier

/-! The two affine insertions are continuous linear maps in the
correction coordinate of the original auxiliary graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1100000

theorem sourceDensity_finiteSum {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : ℕ) (S : Finset ι) (f : ι → HarmonicLp p) (l : ℤ) :
    sourceDensity s (∑ i ∈ S, f i) l =ᵐ[volume] (∑ i ∈ S, sourceDensity s (f i)) l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure Space3)] with k hk
    simp only [Finset.sum_empty, sourceDensity, lp.coeFn_zero, hk, Pi.zero_apply, mul_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (sourceDensity_add s (f i) (∑ j ∈ S, f j) l).trans
      ((EventuallyEq.rfl (f := sourceDensity s (f i) l)).add ih)

private def graphValueCLM (Q : ℝ) : ModeGraph Q →L[ℂ] HarmonicLp 1 :=
  (ContinuousLinearMap.fst ℂ _ _).comp (ModeGraph Q).subtypeL

private def graphRateAmbientCLM (Q : ℝ) (i : Axis) :
    ModeGraph Q →L[ℂ] HarmonicLp 1 × HarmonicLp 2 :=
  let L := (ContinuousLinearMap.snd ℂ _ _).comp (ModeGraph Q).subtypeL
  (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _)).comp L).prod
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)).comp L)

private def graphRateCLM (Q : ℝ) (i : Axis) : ModeGraph Q →L[ℂ] RateSource :=
  (graphRateAmbientCLM Q i).codRestrict (SourceIntersection 2) fun z l =>
    EventuallyEq.trans (z.property.1 i l) (EventuallyEq.symm (z.property.2 i l))

private theorem graphRate_density (s : ℕ) {Q : ℝ} (i : Axis) (z : ModeGraph Q) (l : ℤ) :
    intersectionDensity s (graphRateCLM Q i z) l =ᵐ[volume]
      fun k => auxModeMultiplier Q i l k * graphDensity s z l k := by
  filter_upwards [z.property.1 i l] with k hk
  change ((auxModeWeight s l k : ℂ)⁻¹) * z.val.2.1 i l k = _
  rw [hk, graphDensity]
  ring

def affineValueCorrectionCLM (Q : ℝ) (i : ValueIndex) : AuxiliaryModeGraph Q →L[ℂ] HarmonicLp 1 :=
  ∑ j : AuxiliarySlot, (auxiliaryValueEntry i j : ℂ) • ((graphValueCLM Q).comp (ContinuousLinearMap.proj j))

def affineRateCorrectionCLM (Q : ℝ) (i : RateIndex) : AuxiliaryModeGraph Q →L[ℂ] RateSource :=
  ∑ j : AuxiliarySlot × Axis, (auxiliaryRateEntry i j : ℂ) • ((graphRateCLM Q j.2).comp (ContinuousLinearMap.proj j.1))

theorem affineValueSource_density (s : ℕ) {Q : ℝ} {H : ValueIndex → ModeDensity}
    (h : ValueIndex → HarmonicLp 1) (hh : ∀ i l, sourceDensity s (h i) l =ᵐ[volume] H i l)
    (z : AuxiliaryModeGraph Q) (i : ValueIndex) (l : ℤ) :
    sourceDensity s (h i + affineValueCorrectionCLM Q i z) l =ᵐ[volume] affineCarrierValues s H z i l := by
  refine (sourceDensity_add s _ _ l).trans ( (hh i l).add ?_)
  simp only [affineValueCorrectionCLM, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  refine (sourceDensity_finiteSum s Finset.univ _ l).trans ?_
  have hsum := ae_all_iff.mpr (fun j : AuxiliarySlot =>
    sourceDensity_smul s (auxiliaryValueEntry i j : ℂ) (graphValueCLM Q (z j)) l)
  filter_upwards [hsum] with k hk
  simp only [Finset.sum_apply, hk]
  rfl

theorem affineRateSource_density (s : ℕ) {Q : ℝ} {W : RateIndex → ModeDensity}
    (w : RateIndex → RateSource) (hw : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume] W i l)
    (z : AuxiliaryModeGraph Q) (i : RateIndex) (l : ℤ) :
    intersectionDensity s (w i + affineRateCorrectionCLM Q i z) l =ᵐ[volume] affineCarrierRates s W z i l := by
  change sourceDensity s ((w i).val.1 + (firstSourceCLM 2) (affineRateCorrectionCLM Q i z)) l =ᵐ[volume] _
  refine (sourceDensity_add s _ _ l).trans ((hw i l).add ?_)
  simp only [affineRateCorrectionCLM, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_sum, map_smul]
  refine (sourceDensity_finiteSum s Finset.univ _ l).trans ?_
  have hterm (j : AuxiliarySlot × Axis) :
      sourceDensity s ((auxiliaryRateEntry i j : ℂ) • (firstSourceCLM 2) (graphRateCLM Q j.2 (z j.1))) l
        =ᵐ[volume] (fun k => (auxiliaryRateEntry i j : ℂ) *
          (auxModeMultiplier Q j.2 l k * graphDensity s (z j.1) l k)) := by
    filter_upwards [sourceDensity_smul s (auxiliaryRateEntry i j : ℂ)
      ((firstSourceCLM 2) (graphRateCLM Q j.2 (z j.1))) l, graphRate_density s j.2 (z j.1) l] with k h₁ h₂
    rw [h₁]
    change (auxiliaryRateEntry i j : ℂ) * intersectionDensity s (graphRateCLM Q j.2 (z j.1)) l k = _
    rw [h₂]
  have hsum := ae_all_iff.mpr hterm
  filter_upwards [hsum] with k hk
  simp only [Finset.sum_apply, hk]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
