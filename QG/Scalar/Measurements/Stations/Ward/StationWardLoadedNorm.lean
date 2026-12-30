import QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

/-! Local Ward costs are bounded by the norms of the loaded paths. -/

open MeasureTheory Set Filter

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWardVirialCost_slices stationWardVirialCost_radialIntegral
  from QG.Scalar.Measurements.Stations.Ward.StationWardVirialCost

set_option autoImplicit false

theorem stationWardLoadedNorm {s l T d : ℝ}
    (hs : 0 < s) (hl : s < l) (hT : l ≤ T) (hd : 0 < d)
    {W Z : ℝ × ℝ → ℝ}
    (regular : ∀ p ∈ Icc s l ×ˢ Icc (0:ℝ) d, ContDiffAt ℝ 1 W p)
    (matchAt : ∀ t ∈ Ioo s l, ∀ x ∈ Ioo (0:ℝ) d, W (t,x) = Z (t,x))
    {P V : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hP : Continuous P) (hV : Continuous V)
    (read : ∀ t ∈ Icc s l, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc 0 d →
      P t x = W (t,x) ∧ V t x = angularSliceDeriv W (t,x)) :
    (∫ t in s..l, ∫ x in (0:ℝ)..d, (Z (t,x))^2 + (angularSliceDeriv Z (t,x))^2) ≤
      (∫ t in (0:ℝ)..T, ‖P t‖^2 + ‖V t‖^2) ∧
    (∫ t in s..l, ∫ x in (0:ℝ)..d, (Z (t,x))^2) ≤
      (∫ t in (0:ℝ)..T, ‖P t‖^2) := by
  let rect := Icc s l ×ˢ Icc (0:ℝ) d
  have hValue : ContinuousOn (fun p => (W p)^2) rect :=
    (show ContinuousOn W rect from fun p hp => (regular p hp).continuousAt.continuousWithinAt).pow 2
  have hTime : ContinuousOn (fun p => (angularSliceDeriv W p)^2) rect :=
    (stationWardVirialCost_slices regular).1.pow 2
  have hMatchCost (cost : ℝ → ℝ → ℝ) :
      (∫ t in s..l, ∫ x in (0:ℝ)..d, cost (Z (t,x)) (angularSliceDeriv Z (t,x))) =
        ∫ t in s..l, ∫ x in (0:ℝ)..d, cost (W (t,x)) (angularSliceDeriv W (t,x)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hl.le
    intro t ht
    apply intervalIntegral.integral_congr_Ioo_of_le hd.le
    intro x hx
    have hEq : EqOn (fun t => W (t,x)) (fun t => Z (t,x)) (Ioo s l) :=
      fun u hu => matchAt u hu x hx
    have hDeriv := (hEq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)).deriv_eq
    change angularSliceDeriv W (t,x) = angularSliceDeriv Z (t,x) at hDeriv
    exact (congrArg₂ cost (hEq ht) hDeriv).symm
  have hRadial {F : ℝ → ℝ} (z : Lp ℝ 2 (volume : Measure ℝ))
      (hz : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc 0 d → z x = F x) :
      (∫ x in (0:ℝ)..d, (F x)^2) ≤ ‖z‖^2 := by
    rw [intervalIntegral.integral_of_le hd.le]
    calc
      _ = ∫ x in Ioc (0:ℝ) d, (z x)^2 := by
        apply integral_congr_ae
        exact (ae_restrict_iff' measurableSet_Ioc).2
          (hz.mono fun x h hx => congrArg (fun a : ℝ => a^2) (h hx).symm)
      _ ≤ ∫ x : ℝ, (z x)^2 :=
        setIntegral_le_integral (Lp.memLp z).integrable_sq (ae_of_all _ fun x => sq_nonneg (z x))
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hPosition (t : ℝ) (ht : t ∈ Icc s l) :
      (∫ x in (0:ℝ)..d, (W (t,x))^2) ≤ ‖P t‖^2 :=
    hRadial (P t) ((read t ht).mono fun _ h hx => (h hx).1)
  have hVelocity (t : ℝ) (ht : t ∈ Icc s l) :
      (∫ x in (0:ℝ)..d, (angularSliceDeriv W (t,x))^2) ≤ ‖V t‖^2 :=
    hRadial (V t) ((read t ht).mono fun _ h hx => (h hx).2)
  have hSlice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F rect) {t : ℝ} (ht : t ∈ Icc s l) :
      IntervalIntegrable (fun x => F (t,x)) volume 0 d :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht, hx⟩)).intervalIntegrable_of_Icc hd.le
  have hExtend {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} (hF : ContinuousOn F rect)
      (hg : Continuous g) (hNonneg : ∀ t, 0 ≤ g t)
      (hBound : ∀ t ∈ Icc s l, (∫ x in (0:ℝ)..d, F (t,x)) ≤ g t) :
      (∫ t in s..l, ∫ x in (0:ℝ)..d, F (t,x)) ≤ ∫ t in (0:ℝ)..T, g t :=
    (intervalIntegral.integral_mono_on hl.le
      ((stationWardVirialCost_radialIntegral hd.le hF).intervalIntegrable_of_Icc hl.le)
      (hg.intervalIntegrable s l) hBound).trans
      (intervalIntegral.integral_mono_interval hs.le hl.le hT
        (ae_restrict_of_ae (ae_of_all _ hNonneg)) (hg.intervalIntegrable 0 T))
  constructor
  · refine (hMatchCost (fun z dz => z^2 + dz^2)).trans_le
      (hExtend (hValue.add hTime) ((hP.norm.pow 2).add (hV.norm.pow 2))
        (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_)
    intro t ht
    change (∫ x in (0:ℝ)..d, (W (t,x))^2 + (angularSliceDeriv W (t,x))^2) ≤ _
    rw [intervalIntegral.integral_add (hSlice hValue ht) (hSlice hTime ht)]
    exact add_le_add (hPosition t ht) (hVelocity t ht)
  · exact (hMatchCost (fun z _ => z^2)).trans_le
      (hExtend hValue (hP.norm.pow 2) (fun _ => sq_nonneg _) hPosition)

end QG.Scalar.Measurements.Stations
