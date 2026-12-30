import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceResidual
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceInverse
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTaylorSmooth
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenTranslation

/-! Smooth dependence of the actual translated reopening update, for
the coordinate Taylor coefficients and frequency-moment inputs. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

local instance : NormedSpace ℝ ValueLoadSource :=
  inferInstanceAs (NormedSpace ℝ ↥(ValueLoadSource.restrictScalars ℝ))

local instance : IsScalarTower ℝ ℂ ValueLoadSource :=
  inferInstanceAs (IsScalarTower ℝ ℂ ↥(ValueLoadSource.restrictScalars ℝ))

local instance : Module ℝ ValueLoadSource :=
  (inferInstance : NormedSpace ℝ ValueLoadSource).toModule

local instance : Module ℝ ResidualSource :=
  inferInstanceAs (Module ℝ ((AuxiliarySlot → ValueLoadSource) × (Axis → AuxiliarySlot → RateSource)))

local instance : IsScalarTower ℝ ℂ ResidualSource :=
  inferInstanceAs (IsScalarTower ℝ ℂ ((AuxiliarySlot → ValueLoadSource) × (Axis → AuxiliarySlot → RateSource)))

private theorem modeMonomial_congr_for_sources {n : ℕ} {f g : Fin (n + 1) → ModeDensity}
    (h : ∀ i l, f i l =ᵐ[volume] g i l) (l : ℤ) :
    modeMonomial n f l =ᵐ[volume] modeMonomial n g l := by
  induction n generalizing l with
  | zero => exact h 0 l
  | succ n ih =>
    exact EventuallyEq.of_eq (congrFun (normalizedModeProduct_congr_ae (h 0)
      (fun m => ih (fun i => h i.succ) m)) l)

private theorem modeTaylorSeries_congr_ae_for_sources {ι : Type*} [Fintype ι]
    (a : TaylorWord ι → ℝ) {f g : ι → ModeDensity}
    (h : ∀ i l, f i l =ᵐ[volume] g i l) (l : ℤ) :
    modeTaylorSeries a f l =ᵐ[volume] modeTaylorSeries a g l := by
  have hm (w : TaylorWord ι) : modeTaylorTerm a f w l =ᵐ[volume] modeTaylorTerm a g w l := by
    filter_upwards [modeMonomial_congr_for_sources (fun i => h (w.2 i)) l] with k hk
    simp only [modeTaylorTerm, hk]
  filter_upwards [ae_all_iff.mpr hm] with k hk
  exact tsum_congr hk

abbrev CoefficientSeries := RateCoefficientIndex → FormalMultilinearSeries ℝ (ValueIndex → ℝ) ℝ

def expandedSourceCoefficients (s : ℕ) (P : CoefficientSeries) (h : ValueIndex → HarmonicLp 1)
    (j : RateCoefficientIndex) : HarmonicLp 1 :=
  (sourceTaylorExpansion s (coordinateTaylorCoefficient (P j))).sum h

def sourceUpdate {Q : ℝ} (s : ℕ) (c : Constants) (P : CoefficientSeries)
    (h : ValueIndex → HarmonicLp 1) (w : RateIndex → RateSource) : AuxiliaryModeGraph Q :=
  let a := expandedSourceCoefficients s P h
  residualSourceInverseCLM s c Q (fun j => residualValueLoad s c a w j, fun i j => residualFluxLoad s a w (j,i))

theorem sourceUpdate_density {Q : ℝ} (s : ℕ) (c : Constants) (P : CoefficientSeries)
    {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    (h : ValueIndex → HarmonicLp 1) (w : RateIndex → RateSource)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h‖ₑ) < (r : ℝ≥0∞))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, sourceDensity s (h i) l =ᵐ[volume] H i l)
    (hW : ∀ i l, intersectionDensity s (w i) l =ᵐ[volume] W i l) (j : AuxiliarySlot) (l : ℤ) :
    let a := fun j => coordinateTaylorCoefficient (P j)
    graphDensity s (sourceUpdate (Q := Q) s c P h w j) l =ᵐ[volume]
      residualInverseModes c Q (rateValueModes c a H W) (fun i j => rateFluxModes a H W (j,i)) j l := by
  intro a
  let u := expandedSourceCoefficients s P h
  let GH := fun j => residualValueLoad s c u w j
  let FH := fun i j => residualFluxLoad s u w (j,i)
  have hd (j l) : sourceDensity s (u j) l =ᵐ[volume] modeTaylorSeries (a j) H l := by
    refine ((sourceTaylorSum_smooth_and_density s (P j) h hr (hR j) ht).2 l).trans ?_
    exact modeTaylorSeries_congr_ae_for_sources (a j) hH l
  refine (graphDensity_residualSourceInverseCLM s c Q (GH, FH) j l).trans ?_
  exact residualInverseModes_congr_ae c Q
    (fun j l => residualValueLoad_density s c u w j hd hW l)
    (fun i j l => residualFluxLoad_density s u w (j,i) hd hW l) j l

theorem contDiffAt_sourceUpdate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℝ} (s : ℕ) (c : Constants) (P : CoefficientSeries)
    {r : ℝ≥0} (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    {h : E → ValueIndex → HarmonicLp 1} {w : E → RateIndex → RateSource} {x : E}
    (hH : ContDiff ℝ (∞ : ℕ∞ω) h) (hW : ContDiff ℝ (∞ : ℕ∞ω) w)
    (ht : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h x‖ₑ) < (r : ℝ≥0∞)) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (fun y => sourceUpdate (Q := Q) s c P (h y) (w y)) x := by
  let U : Set E := {y | normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h y‖ₑ) < (r : ℝ≥0∞)}
  have hc : Continuous (fun y : E => normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * ‖h y‖ₑ)) :=
    (ENNReal.continuous_const_mul
      (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top).ne).comp
      ((ENNReal.continuous_const_mul (by simp)).comp hH.continuous.enorm)
  have hU : IsOpen U := isOpen_lt hc continuous_const
  let a := fun y => expandedSourceCoefficients s P (h y)
  have ha (j : RateCoefficientIndex) : ContDiffOn ℝ (∞ : ℕ∞ω) (fun y => a y j) U := by
    intro y hy
    have hay := (sourceTaylorSum_smooth_and_density s (P j) (h y) hr (hR j) hy).1
    exact (hay.comp y hH.contDiffAt).contDiffWithinAt
  have hw (i : RateIndex) : ContDiffOn ℝ (∞ : ℕ∞ω) (fun y => w y i) U :=
    (((ContinuousLinearMap.proj i : (RateIndex → RateSource) →L[ℝ] RateSource).contDiff.comp hW)).contDiffOn
  have hloads : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun y => ((fun j => residualValueLoad s c (a y) (w y) j,
        fun i j => residualFluxLoad s (a y) (w y) (j,i)) : ResidualSource)) U :=
    (contDiffOn_pi.mpr fun j => contDiffOn_residualValueLoad s c j hU ha hw).prodMk
      (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => contDiffOn_residualFluxLoad s (j,i) ha hw)
  exact (((residualSourceInverseCLM s c Q).restrictScalars ℝ).contDiff.contDiffOn.comp hloads
    (Set.mapsTo_univ _ _)).contDiffAt (hU.mem_nhds ht)

end QG.Scalar.Geometry.AuxiliaryPrice
