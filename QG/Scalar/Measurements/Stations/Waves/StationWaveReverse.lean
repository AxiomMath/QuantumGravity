import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison

/-! Reverse energy comparison on a characteristic triangle. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterGraph_map_mem seedMaster_graphFlux_mono
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

/-- Control the characteristic flux by the energy on the spacelike cut. -/
theorem stationWaveReverse {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (E F E₀ F₀ : ℝ × ℝ → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle 1 R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle 1 R))
    (hAxis : ∀ u ∈ Icc 0 R, F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hGraph : ∀ r ∈ Ioc 0 R, 0 ≤ E (R-r,r) + F (R-r,r))
    (hDiv : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      angularSliceDeriv E p + radialSliceDeriv F p ≤ C * E p) :
    (∫ r in (0:ℝ)..R, E (R-r,r) + F (R-r,r)) ≤ Real.exp (C*R) *
      ∫ r in (0:ℝ)..R, E (0,r) := by
  let w (p : ℝ × ℝ) := -Real.exp (C * (R - p.1))
  let WE (p : ℝ × ℝ) := w p * E p
  let WF (p : ℝ × ℝ) := w p * F p
  have hw : ContDiff ℝ 1 w := ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp).neg
  have hWeightedDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      0 ≤ angularSliceDeriv WE p + radialSliceDeriv WF p := by
    obtain ⟨he,hf⟩ := hRegular p hp hr
    have hwu : HasDerivAt (fun u => w (u,p.2)) (Real.exp (C * (R - p.1)) * C) p.1 := by
      have hu := (hasDerivAt_const p.1 R).sub (hasDerivAt_id' p.1)
      simpa only [w,Pi.sub_def,Pi.neg_def,zero_sub,mul_one,mul_neg,neg_neg] using ((hu.const_mul C).exp).neg
    have hwr : HasDerivAt (fun r => w (p.1,r)) 0 p.2 :=
      hasDerivAt_const p.2 (w p)
    have hEu : angularSliceDeriv WE p =
        Real.exp (C * (R - p.1)) * C * E p + w p * angularSliceDeriv E p :=
      (hwu.fun_mul (seedUpper_sliceU (he.differentiableAt one_ne_zero))).deriv
    have hFr : radialSliceDeriv WF p = w p * radialSliceDeriv F p := by
      have h := hwr.fun_mul (seedUpper_sliceR (hf.differentiableAt one_ne_zero))
      exact (h.congr_deriv (by simp only [zero_mul,zero_add])).deriv
    rw [hEu,hFr,show Real.exp (C * (R - p.1)) * C * E p + w p * angularSliceDeriv E p +
      w p * radialSliceDeriv F p = Real.exp (C * (R - p.1)) *
        (C * E p - (angularSliceDeriv E p + radialSliceDeriv F p)) by
          unfold w
          ring]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hDiv p hp hr))
  have hCompare := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR
    WE WF (fun p => w p * E₀ p) (fun p => w p * F₀ p)
    (hw.continuous.continuousOn.mul hE₀) (hw.continuous.continuousOn.mul hF₀)
    (fun u hu => by rw [hAxis u (by simpa only [one_mul] using hu),mul_zero])
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hMatch p hp hr
      exact ⟨by rw [he],by rw [hf]⟩)
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hRegular p hp hr
      exact ⟨hw.contDiffAt.mul he,hw.contDiffAt.mul hf⟩)
    hWeightedDiv
  have hCompare' : (∫ r in (0:ℝ)..R, -Real.exp (C*R) * E (0,r)) ≤
      ∫ r in (0:ℝ)..R, -Real.exp (C*r) * (E (R-r,r) + F (R-r,r)) := by
    simpa only [WE,WF,w,one_mul,sub_zero,sub_sub_cancel,← mul_add] using hCompare
  simp only [neg_mul,intervalIntegral.integral_neg,neg_le_neg_iff] at hCompare'
  rw [intervalIntegral.integral_const_mul] at hCompare'
  have hMap : MapsTo (fun r : ℝ => (R-r,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) := by
    intro r hr
    simpa only [one_mul] using seedMasterGraph_map_mem (s := 1) zero_le_one
      ⟨zero_le_one,le_rfl⟩ hr
  have hGraphCont : ContinuousOn (fun r => E₀ (R-r,r) + F₀ (R-r,r)) (Icc 0 R) := by
    have hc : Continuous (fun r : ℝ => (R-r,r)) :=
      (continuous_const.sub continuous_id).prodMk continuous_id
    exact (hE₀.comp hc.continuousOn hMap).add (hF₀.comp hc.continuousOn hMap)
  have hGraphInt : IntervalIntegrable (fun r => E (R-r,r) + F (R-r,r)) volume 0 R := by
    refine (hGraphCont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0:ℝ) R))] with r hr
    rw [uIoc_of_le hR.le] at hr
    obtain ⟨he,hf⟩ := hMatch _ (hMap ⟨hr.1.le,hr.2⟩) hr.1
    rw [he,hf]
  have hwGraph : Continuous (fun r : ℝ => Real.exp (C*r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine le_trans ?_ hCompare'
  apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
    hGraphInt (hGraphInt.continuousOn_mul hwGraph.continuousOn)
  intro r hr
  have hwLower : 1 ≤ Real.exp (C*r) := Real.one_le_exp (mul_nonneg hC hr.1.le)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hwLower (hGraph r ⟨hr.1,hr.2.le⟩)

end QG.Scalar.Measurements.Stations
