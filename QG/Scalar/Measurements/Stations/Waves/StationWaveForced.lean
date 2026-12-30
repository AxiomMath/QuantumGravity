import QG.Scalar.Measurements.Stations.Waves.StationWaveComparison
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! A forced comparison on a characteristic triangle with zero graph flux. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterGraph_map_mem seedMaster_graphFlux_mono
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false

/-- A nonnegative future primitive bounds the cut integral when the
characteristic flux vanishes. -/
theorem stationWaveForced {R C D : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (E F E₀ F₀ P : ℝ × ℝ → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle 1 R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle 1 R))
    (hAxis : ∀ u ∈ Icc 0 R, F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hGraph : ∀ r ∈ Ioc 0 R, E (R-r,r) + F (R-r,r) = 0)
    (hP : ContDiff ℝ 1 P)
    (hCost : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 ≤ P p ∧ angularSliceDeriv P p ≤ 0)
    (hDiv : ∀ p ∈ seedMasterGraphTriangle 1 R, 0 < p.2 →
      D * angularSliceDeriv P p - C * E p ≤ angularSliceDeriv E p + radialSliceDeriv F p) :
    (∫ r in (0:ℝ)..R, E (0,r)) ≤ D * Real.exp (C*R) * ∫ r in (0:ℝ)..R, P (0,r) := by
  let M := D * Real.exp (C*R)
  let w (p : ℝ × ℝ) := Real.exp (C * p.1)
  let WE (p : ℝ × ℝ) := w p * E p - M * P p
  let WF (p : ℝ × ℝ) := w p * F p
  let WE₀ (p : ℝ × ℝ) := w p * E₀ p - M * P p
  let WF₀ (p : ℝ × ℝ) := w p * F₀ p
  have hM : 0 ≤ M := mul_nonneg hD (Real.exp_pos _).le
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_fst).exp
  have hWeightedDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      0 ≤ angularSliceDeriv WE p + radialSliceDeriv WF p := by
    obtain ⟨he,hf⟩ := hRegular p hp hr
    have hwu : HasDerivAt (fun u => w (u,p.2)) (w p * C) p.1 := by
      simpa only [w, mul_one] using (((hasDerivAt_id' p.1).const_mul C).exp)
    have hwr : HasDerivAt (fun r => w (p.1,r)) 0 p.2 :=
      hasDerivAt_const p.2 (w p)
    have hEu : angularSliceDeriv WE p =
        w p * C * E p + w p * angularSliceDeriv E p - M * angularSliceDeriv P p :=
      ((hwu.fun_mul (seedUpper_sliceU he.differentiableAt_one)).fun_sub
        ((seedUpper_sliceU hP.contDiffAt.differentiableAt_one).const_mul M)).deriv
    have hFr : radialSliceDeriv WF p = w p * radialSliceDeriv F p := by
      have h := hwr.fun_mul (seedUpper_sliceR hf.differentiableAt_one)
      exact (h.congr_deriv (by simp only [zero_mul, zero_add])).deriv
    have hpR : p.1 ≤ R := by
      have hp₁ := hp.2.2
      rw [one_mul] at hp₁
      exact hp₁.trans (sub_le_self _ hp.1.1)
    have hwR : D * w p ≤ M :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpR hC)) hD
    have hsource : M * angularSliceDeriv P p ≤
        w p * (C * E p + (angularSliceDeriv E p + radialSliceDeriv F p)) := by
      calc
        _ ≤ (D * w p) * angularSliceDeriv P p :=
          mul_le_mul_of_nonpos_right hwR (hCost p hp).2
        _ = w p * (D * angularSliceDeriv P p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hDiv p hp hr]) (Real.exp_pos _).le
    rw [hEu, hFr]
    linarith only [hsource]
  have hFlux := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR WE WF WE₀ WF₀
    ((hw.continuous.continuousOn.mul hE₀).sub
      (continuousOn_const.mul hP.continuous.continuousOn))
    (hw.continuous.continuousOn.mul hF₀)
    (fun u hu => by simp only [WF₀, hAxis u (by simpa only [one_mul] using hu), mul_zero])
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hMatch p hp hr
      simp only [WE₀, WF₀, WE, WF, he, hf, and_self])
    (fun p hp hr => by
      obtain ⟨he,hf⟩ := hRegular p hp hr
      exact ⟨(hw.contDiffAt.mul he).sub (contDiffAt_const.mul hP.contDiffAt), hw.contDiffAt.mul hf⟩)
    hWeightedDiv
  simp only [one_mul] at hFlux
  have hGraphNonpos : (∫ r in (0:ℝ)..R, WE (R-r,r) + WF (R-r,r)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hR.le]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp : (R-r,r) ∈ seedMasterGraphTriangle 1 R := by
      simpa only [one_mul] using seedMasterGraph_map_mem (s := 1) zero_le_one
        ⟨zero_le_one,le_rfl⟩ (Ioc_subset_Icc_self hr)
    change w (R-r,r) * E (R-r,r) - M * P (R-r,r) + w (R-r,r) * F (R-r,r) ≤ 0
    rw [sub_add_eq_add_sub, ← mul_add, hGraph r hr, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hM (hCost (R-r,r) hp).1)
  have hCut : IntervalIntegrable (fun r => E (0,r)) volume 0 R := by
    have hMap : MapsTo (fun r : ℝ => (0,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) := by
      intro r hr
      simpa only [zero_mul] using seedMasterGraph_map_mem (s := 1) zero_le_one
        ⟨le_rfl,zero_le_one⟩ hr
    have hc := hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hMap
    refine (hc.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    rw [uIoc_of_le hR.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hMatch (0,r) (hMap (Ioc_subset_Icc_self hr)) hr.1).1
  have hPCut : IntervalIntegrable (fun r => M * P (0,r)) volume 0 R :=
    (continuous_const.mul (hP.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have hBound := hFlux.trans hGraphNonpos
  change (∫ r in (0:ℝ)..R, w (0,r) * E (0,r) - M * P (0,r)) ≤ 0 at hBound
  simp only [w, mul_zero, Real.exp_zero, one_mul] at hBound
  rw [intervalIntegral.integral_sub hCut hPCut, intervalIntegral.integral_const_mul] at hBound
  exact sub_nonpos.mp hBound

end QG.Scalar.Measurements.Stations
