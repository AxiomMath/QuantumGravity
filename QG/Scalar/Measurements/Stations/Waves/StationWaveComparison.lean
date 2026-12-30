import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphComparison

/-! One-sided energy comparison on a characteristic triangle. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterGraph_map_mem seedMaster_graphFlux_mono
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

/-- Control the energy on the spacelike cut by the flux on the characteristic face. -/
theorem stationWaveComparison {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (E F E₀ F₀ : ℝ × ℝ → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle 1 R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle 1 R))
    (hAxis : ∀ u ∈ Icc 0 R, F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hGraph : ∀ r ∈ Ioc 0 R, 0 ≤ E (R-r,r) + F (R-r,r))
    (hDiv : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      -(C * E p) ≤ angularSliceDeriv E p + radialSliceDeriv F p) :
    (∫ r in (0:ℝ)..R, E (0,r)) ≤ Real.exp (C*R) *
      ∫ r in (0:ℝ)..R, E (R-r,r) + F (R-r,r) := by
  let w (p : ℝ × ℝ) := Real.exp (C * p.1)
  let WE (p : ℝ × ℝ) := w p * E p
  let WF (p : ℝ × ℝ) := w p * F p
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_fst).exp
  have hWeightedDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      0 ≤ angularSliceDeriv WE p + radialSliceDeriv WF p := by
    obtain ⟨he,hf⟩ := hRegular p hp hr
    have hwu : HasDerivAt (fun u => w (u,p.2)) (w p * C) p.1 := by
      simpa only [w,mul_one] using (((hasDerivAt_id' p.1).const_mul C).exp)
    have hwr : HasDerivAt (fun r => w (p.1,r)) 0 p.2 :=
      hasDerivAt_const p.2 (w p)
    have hEu : angularSliceDeriv WE p = w p * C * E p + w p * angularSliceDeriv E p :=
      (hwu.fun_mul (seedUpper_sliceU (he.differentiableAt one_ne_zero))).deriv
    have hFr : radialSliceDeriv WF p = w p * radialSliceDeriv F p := by
      have h := hwr.fun_mul (seedUpper_sliceR (hf.differentiableAt one_ne_zero))
      exact (h.congr_deriv (by simp only [zero_mul,zero_add])).deriv
    rw [hEu,hFr,show w p * C * E p + w p * angularSliceDeriv E p + w p * radialSliceDeriv F p =
      w p * (C * E p + (angularSliceDeriv E p + radialSliceDeriv F p)) by ring]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [hDiv p hp hr])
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
  have hCompare' : (∫ r in (0:ℝ)..R, E (0,r)) ≤
      ∫ r in (0:ℝ)..R, Real.exp (C*(R-r)) * (E (R-r,r) + F (R-r,r)) := by
    simpa only [WE,WF,w,one_mul,mul_zero,Real.exp_zero,← mul_add] using hCompare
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
  have hwGraph : Continuous (fun r : ℝ => Real.exp (C*(R-r))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  refine hCompare'.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
    (hGraphInt.continuousOn_mul hwGraph.continuousOn) (hGraphInt.const_mul _)
  intro r hr
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self R hr.1.le) hC))
    (hGraph r ⟨hr.1,hr.2.le⟩)

end QG.Scalar.Measurements.Stations
