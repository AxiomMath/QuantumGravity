import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! Forward flux control from the initial cut to the characteristic face. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_graphFlux_mono from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

theorem stationLift_flux {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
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
    IntervalIntegrable (fun r => E (0,r)) volume 0 R ∧
    IntervalIntegrable (fun r => E (R-r,r) + F (R-r,r)) volume 0 R ∧
    (∫ r in (0:ℝ)..R, E (R-r,r) + F (R-r,r)) ≤ Real.exp (C*R) *
      ∫ r in (0:ℝ)..R, E (0,r) := by
  have hTraceInt {f₀ f : ℝ → ℝ} (hCont : ContinuousOn f₀ (Icc 0 R))
      (hEq : EqOn f₀ f (Ioc 0 R)) : IntervalIntegrable f volume 0 R := by
    refine (hCont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0 : ℝ) R))] with r hr
    exact hEq (by rwa [uIoc_of_le hR.le] at hr)
  have hCutMap : MapsTo (fun r : ℝ => (0,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) :=
    fun r hr => ⟨hr, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hr.2)⟩
  have hGraphMap : MapsTo (fun r : ℝ => (R-r,r)) (Icc 0 R) (seedMasterGraphTriangle 1 R) :=
    fun r hr => ⟨hr, sub_nonneg.mpr hr.2, (one_mul _).symm.le⟩
  have hGraphLine : Continuous (fun r : ℝ => (R-r,r)) :=
    (continuous_const.sub continuous_id).prodMk continuous_id
  have hCutInt : IntervalIntegrable (fun r => E (0,r)) volume 0 R := by
    refine hTraceInt (hE₀.comp (continuous_const.prodMk continuous_id).continuousOn hCutMap) ?_
    intro r hr
    exact (hMatch _ (hCutMap ⟨hr.1.le, hr.2⟩) hr.1).1
  have hGraphInt : IntervalIntegrable (fun r => E (R-r,r) + F (R-r,r)) volume 0 R := by
    refine hTraceInt ((hE₀.comp hGraphLine.continuousOn hGraphMap).add
      (hF₀.comp hGraphLine.continuousOn hGraphMap)) ?_
    intro r hr
    obtain ⟨he, hf⟩ := hMatch _ (hGraphMap ⟨hr.1.le, hr.2⟩) hr.1
    exact congrArg₂ (· + ·) he hf
  let w (p : ℝ × ℝ) := Real.exp ((-C) * p.1)
  let WE (p : ℝ × ℝ) := w p * E p
  let WF (p : ℝ × ℝ) := w p * F p
  have hw : ContDiff ℝ 1 w := (contDiff_const.mul contDiff_fst).exp
  have hWeightedDiv (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 R) (hr : 0 < p.2) :
      angularSliceDeriv WE p + radialSliceDeriv WF p ≤ 0 := by
    obtain ⟨he, hf⟩ := hRegular p hp hr
    have hwu : HasDerivAt (fun u => w (u,p.2)) (w p * (-C)) p.1 := by
      simpa only [w, mul_one] using (((hasDerivAt_id' p.1).const_mul (-C)).exp)
    have hwr : HasDerivAt (fun r => w (p.1,r)) 0 p.2 := hasDerivAt_const p.2 (w p)
    have hEu : angularSliceDeriv WE p = w p * (-C) * E p + w p * angularSliceDeriv E p :=
      (hwu.fun_mul (seedUpper_sliceU he.differentiableAt_one)).deriv
    have hFr : radialSliceDeriv WF p = w p * radialSliceDeriv F p := by
      have h := hwr.fun_mul (seedUpper_sliceR hf.differentiableAt_one)
      exact (h.congr_deriv (by simp only [zero_mul, zero_add])).deriv
    rw [hEu, hFr, show w p * (-C) * E p + w p * angularSliceDeriv E p +
      w p * radialSliceDeriv F p =
        w p * ((angularSliceDeriv E p + radialSliceDeriv F p) - C * E p) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hDiv p hp hr))
  have hCompare := seedMaster_graphFlux_mono (s := 1) zero_lt_one hR
    (-WE) (-WF) (fun p => -(w p * E₀ p)) (fun p => -(w p * F₀ p))
    (hw.continuous.continuousOn.mul hE₀).neg (hw.continuous.continuousOn.mul hF₀).neg
    (fun u hu => by rw [hAxis u (by simpa only [one_mul] using hu), mul_zero, neg_zero])
    (fun p hp hr => by
      obtain ⟨he, hf⟩ := hMatch p hp hr
      exact ⟨by simp only [Pi.neg_apply, WE, he], by simp only [Pi.neg_apply, WF, hf]⟩)
    (fun p hp hr => by
      obtain ⟨he, hf⟩ := hRegular p hp hr
      exact ⟨(hw.contDiffAt.mul he).neg, (hw.contDiffAt.mul hf).neg⟩)
    (fun p hp hr => by
      simp only [angularSliceDeriv, radialSliceDeriv, Pi.neg_apply, deriv.fun_neg, ← neg_add]
      exact neg_nonneg.mpr (hWeightedDiv p hp hr))
  have hWeighted :
      (∫ r in (0:ℝ)..R, Real.exp ((-C)*(R-r)) * (E (R-r,r) + F (R-r,r))) ≤
        ∫ r in (0:ℝ)..R, E (0,r) := by
    simpa only [Pi.neg_apply, WE, WF, w, one_mul, mul_zero, Real.exp_zero, ← neg_add,
      ← mul_add, intervalIntegral.integral_neg, neg_le_neg_iff] using hCompare
  have hwGraph : Continuous (fun r : ℝ => Real.exp ((-C)*(R-r))) := hw.continuous.comp hGraphLine
  have hLower : Real.exp ((-C)*R) * (∫ r in (0:ℝ)..R, E (R-r,r) + F (R-r,r)) ≤
      ∫ r in (0:ℝ)..R, Real.exp ((-C)*(R-r)) * (E (R-r,r) + F (R-r,r)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
      (hGraphInt.const_mul _) (hGraphInt.continuousOn_mul hwGraph.continuousOn)
    intro r hr
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_self R hr.1.le) (neg_nonpos.mpr hC)))
      (hGraph r ⟨hr.1, hr.2.le⟩)
  have hBound := mul_le_mul_of_nonneg_left (hLower.trans hWeighted) (Real.exp_pos (C*R)).le
  have hCancel : Real.exp (C*R) * Real.exp ((-C)*R) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [← mul_assoc, hCancel, one_mul] at hBound
  exact ⟨hCutInt, hGraphInt, hBound⟩

end QG.Scalar.Measurements.Stations
