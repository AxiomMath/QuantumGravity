import QG.Scalar.Measurements.Stations.Waves.StationWaveForced

/-! A forward estimate for the graph flux of a forced current. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Fields

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterGraph_map_mem seedMaster_graphFlux_mono
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

theorem flight_forward_flux {R C D : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (E F E₀ F₀ P : ℝ × ℝ → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle 1 R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle 1 R))
    (hAxis : ∀ u ∈ Icc 0 R, F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hGraph : ∀ r ∈ Ioc 0 R, 0 ≤ E (R-r,r) + F (R-r,r))
    (hP : ContDiff ℝ 1 P)
    (hCost : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 ≤ P p ∧ angularSliceDeriv P p ≤ 0)
    (hDiv : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      angularSliceDeriv E p + radialSliceDeriv F p ≤ C * E p - D * angularSliceDeriv P p) :
    IntervalIntegrable (fun r => E (R-r,r) + F (R-r,r)) volume 0 R ∧
      (∫ r in (0:ℝ)..R, E (R-r,r) + F (R-r,r)) ≤
        Real.exp (C*R) * ((∫ r in (0:ℝ)..R, E (0,r)) + D * ∫ r in (0:ℝ)..R, P (0,r)) := by
  let w (p : ℝ × ℝ) := Real.exp ((-C) * p.1)
  let WE (p : ℝ × ℝ) := -(w p * E p + D * P p)
  let WF (p : ℝ × ℝ) := -(w p * F p)
  let WE₀ (p : ℝ × ℝ) := -(w p * E₀ p + D * P p)
  let WF₀ (p : ℝ × ℝ) := -(w p * F₀ p)
  let graph (r : ℝ) := E (R-r,r) + F (R-r,r)
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_fst).exp
  have hWeightedDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      0 ≤ angularSliceDeriv WE p + radialSliceDeriv WF p := by
    obtain ⟨he,hf⟩ := hRegular p hp hr
    have hwu : HasDerivAt (fun u => w (u,p.2)) (w p * (-C)) p.1 := by
      simpa only [w, mul_one] using (((hasDerivAt_id' p.1).const_mul (-C)).exp)
    have hwr : HasDerivAt (fun r => w (p.1,r)) 0 p.2 := hasDerivAt_const p.2 (w p)
    have hEu : angularSliceDeriv WE p =
        -(w p * (-C) * E p + w p * angularSliceDeriv E p + D * angularSliceDeriv P p) :=
      (((hwu.fun_mul (seedUpper_sliceU he.differentiableAt_one)).fun_add
        ((seedUpper_sliceU hP.contDiffAt.differentiableAt_one).const_mul D)).neg).deriv
    have hFr : radialSliceDeriv WF p = -(w p * radialSliceDeriv F p) := by
      have h := (hwr.fun_mul (seedUpper_sliceR hf.differentiableAt_one)).neg
      exact (h.congr_deriv (by simp only [zero_mul, zero_add])).deriv
    have hw₁ : w p ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) hp.2.1)
    have hDivWeighted : w p * (angularSliceDeriv E p + radialSliceDeriv F p) ≤
        w p * (C * E p - D * angularSliceDeriv P p) :=
      mul_le_mul_of_nonneg_left (hDiv p hp hr) (Real.exp_pos _).le
    have hSource : 0 ≤ D * (1 - w p) * (-angularSliceDeriv P p) :=
      mul_nonneg (mul_nonneg hD (sub_nonneg.mpr hw₁)) (neg_nonneg.mpr (hCost p hp).2)
    rw [hEu, hFr]
    linarith only [hDivWeighted,hSource]
  have hCompare := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR WE WF WE₀ WF₀
    (((hw.continuous.continuousOn.mul hE₀).add
      (continuousOn_const.mul hP.continuous.continuousOn)).neg)
    (hw.continuous.continuousOn.mul hF₀).neg
    (fun u hu => by simp only [WF₀, hAxis u (by simpa only [one_mul] using hu), mul_zero, neg_zero])
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hMatch p hp hr
      simp only [WE₀, WF₀, WE, WF, he, hf, and_self])
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hRegular p hp hr
      exact ⟨((hw.contDiffAt.mul he).add (contDiffAt_const.mul hP.contDiffAt)).neg,
        (hw.contDiffAt.mul hf).neg⟩)
    hWeightedDiv
  have hSignedGraph (r : ℝ) : WE (R-r,r) + WF (R-r,r) =
      -(w (R-r,r) * graph r + D * P (R-r,r)) := by
    dsimp only [WE, WF, graph]
    ring
  have hForward : (∫ r in (0:ℝ)..R, w (R-r,r) * graph r + D * P (R-r,r)) ≤
      ∫ r in (0:ℝ)..R, E (0,r) + D * P (0,r) := by
    simp_rw [one_mul, hSignedGraph, intervalIntegral.integral_neg] at hCompare
    simp only [WE, w, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_neg] at hCompare
    exact neg_le_neg_iff.mp hCompare
  have hGraphMap : MapsTo (fun r : ℝ => (R-r,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) := by
    intro r hr
    simpa only [one_mul] using seedMasterGraph_map_mem (s := 1) zero_le_one
      ⟨zero_le_one,le_rfl⟩ hr
  have hGraphCont : ContinuousOn (fun r => E₀ (R-r,r) + F₀ (R-r,r)) (Icc 0 R) := by
    have hc : Continuous (fun r : ℝ => (R-r,r)) :=
      (continuous_const.sub continuous_id).prodMk continuous_id
    exact (hE₀.comp hc.continuousOn hGraphMap).add (hF₀.comp hc.continuousOn hGraphMap)
  have hGraphInt : IntervalIntegrable graph volume 0 R := by
    refine (hGraphCont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    rw [uIoc_of_le hR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨he,hf⟩ := hMatch _ (hGraphMap (Ioc_subset_Icc_self hr)) hr.1
    simp only [graph, he, hf]
  have hCutInt : IntervalIntegrable (fun r => E (0,r)) volume 0 R := by
    have hMap : MapsTo (fun r : ℝ => (0,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) := by
      intro r hr
      simpa only [zero_mul] using seedMasterGraph_map_mem (s := 1) zero_le_one
        ⟨le_rfl,zero_le_one⟩ hr
    have hc := hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hMap
    refine (hc.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    rw [uIoc_of_le hR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hMatch (0,r) (hMap (Ioc_subset_Icc_self hr)) hr.1).1
  have hwGraph : Continuous (fun r : ℝ => w (R-r,r)) :=
    hw.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hPGraph : IntervalIntegrable (fun r => D * P (R-r,r)) volume 0 R :=
    (continuous_const.mul (hP.continuous.comp ((continuous_const.sub continuous_id).prodMk
      continuous_id))).intervalIntegrable _ _
  have hPCut : IntervalIntegrable (fun r => D * P (0,r)) volume 0 R :=
    (continuous_const.mul (hP.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hLower : (∫ r in (0:ℝ)..R, Real.exp (-(C*R)) * graph r) ≤
      ∫ r in (0:ℝ)..R, w (R-r,r) * graph r + D * P (R-r,r) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
      (hGraphInt.const_mul _) ((hGraphInt.continuousOn_mul hwGraph.continuousOn).add hPGraph)
    intro r hr
    have hr' : r ∈ Ioc 0 R := ⟨hr.1,hr.2.le⟩
    have hwLower : Real.exp (-(C*R)) ≤ w (R-r,r) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using
        mul_le_mul_of_nonpos_left (sub_le_self R hr.1.le) (neg_nonpos.mpr hC)
    exact (mul_le_mul_of_nonneg_right hwLower (hGraph r hr')).trans
      (le_add_of_nonneg_right (mul_nonneg hD (hCost _ (hGraphMap (Ioc_subset_Icc_self hr'))).1))
  have hBound := hLower.trans hForward
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hCutInt hPCut,
    intervalIntegral.integral_const_mul] at hBound
  have hScaled := mul_le_mul_of_nonneg_left hBound (Real.exp_pos (C*R)).le
  have hCancel : Real.exp (C*R) * Real.exp (-(C*R)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hCancel, one_mul] at hScaled
  exact ⟨hGraphInt,hScaled⟩

end QG.Scalar.Fields
