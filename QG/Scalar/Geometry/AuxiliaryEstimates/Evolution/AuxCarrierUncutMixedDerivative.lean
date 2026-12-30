import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A continuous spatial derivative of the time rate differentiates the spatial rate in time. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Commute one time and one spatial derivative when only the spatial
derivative of the time rate is initially known to exist. -/
theorem hasDerivAt_spaceRate_of_timeRate {I : Set ℝ} (hI : IsOpen I) (hIconv : OrdConnected I)
    {F A B C : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (I ×ˢ univ)) (hC : ContinuousOn C (I ×ˢ univ))
    (hTime : ∀ t ∈ I, ∀ x, HasDerivAt (fun τ => F (τ,x)) (A (t,x)) t)
    (hSpace : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => F (t,y)) (B (t,x)) x)
    (hMixed : ∀ t ∈ I, ∀ x, HasDerivAt (fun y => A (t,y)) (C (t,x)) x)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun τ => B (τ,x)) (C (t,x)) t := by
  have hAc (y : ℝ) : ContinuousOn (fun s => A (s,y)) I :=
    hA.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ _⟩)
  have hCc : ContinuousOn (fun s => C (s,x)) I :=
    hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ _⟩)
  have hCMeas := hCc.stronglyMeasurableAtFilter hI t ht (μ := volume)
  have hInt : HasDerivAt (fun s => ∫ r in t..s, C (r,x)) (C (t,x)) t :=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl) hCMeas
      (hCc.continuousAt (hI.mem_nhds ht))
  refine (hInt.const_add (B (t,x))).congr_of_eventuallyEq ?_
  filter_upwards [(show I ∈ 𝓝 t from hI.mem_nhds ht)] with s hs
  have hsub : uIcc t s ⊆ I := hIconv.uIcc_subset ht hs
  have hSub : Ι t s ⊆ I := uIoc_subset_uIcc.trans hsub
  have hAC (y : ℝ) := (hAc y).mono hsub
  have hCC := hCc.mono hsub
  let K : Set (ℝ × ℝ) := uIcc t s ×ˢ Metric.closedBall x 1
  have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hC.mono (show K ⊆ I ×ˢ univ from fun p hp => ⟨hsub hp.1,mem_univ _⟩))
  have hD : HasDerivAt (fun y => ∫ r in t..s, A (r,y)) (∫ r in t..s, C (r,x)) x := by
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball x 1) (bound := fun _ => M) (Metric.ball_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun y => (hAC y).aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono_set _ uIoc_subset_uIcc))
      ((hAC x).intervalIntegrable) (hCC.aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono_set _ uIoc_subset_uIcc))
      (Eventually.of_forall fun r hr y hy => hM (r,y) ⟨uIoc_subset_uIcc hr,Metric.ball_subset_closedBall hy⟩)
      (intervalIntegrable_const) (Eventually.of_forall fun r hr y _ => hMixed r (hSub hr) y)).2
  have hEq (y : ℝ) : (∫ r in t..s, A (r,y)) = F (s,y) - F (t,y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hTime r (hsub hr) y)
      ((hAC y).intervalIntegrable)
  have hD' := (hSpace s hs x).sub (hSpace t ht x)
  have hE := (hD.congr_of_eventuallyEq (Eventually.of_forall fun y => (hEq y).symm)).unique hD'
  linarith

end QG.Scalar.Geometry.AuxiliaryPrice
