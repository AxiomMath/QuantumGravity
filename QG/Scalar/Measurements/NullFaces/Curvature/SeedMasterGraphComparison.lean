import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! Two-sided exponential comparison of the cut and tilted energy fluxes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Interval

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterGraph_map_mem seedMaster_graphFlux_mono
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Transfer the energy on the areal cut to the graph `u = s * (R - r)`.
The two currents have continuous extensions to the closed triangle, and
the radial current vanishes on the axis. -/
theorem seedMaster_graphEnergyComparison {s R C : ℝ} (hs : 0 < s) (hR : 0 < R) (hC : 0 ≤ C)
    (E F E₀ F₀ : QuotientPoint → ℝ)
    (hE₀ : ContinuousOn E₀ (seedMasterGraphTriangle s R))
    (hF₀ : ContinuousOn F₀ (seedMasterGraphTriangle s R))
    (hAxis : ∀ u ∈ Icc 0 (s * R), F₀ (u,0) = 0)
    (hMatch : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 → E₀ p = E p ∧ F₀ p = F p)
    (hRegular : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p)
    (hCut : ∀ r ∈ Ioc 0 R, 0 ≤ E (0,r))
    (_hGraph : ∀ r ∈ Ioc 0 R, 0 ≤ E (s * (R - r),r) + s * F (s * (R - r),r))
    (hDiv : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      |angularSliceDeriv E p + radialSliceDeriv F p| ≤ C * (E p + s * F p)) :
    let g (r : ℝ) := s * (R - r)
    let cut := ∫ r in (0 : ℝ)..R, E (0,r)
    let graph := ∫ r in (0 : ℝ)..R, E (g r,r) + s * F (g r,r)
    Real.exp (-(C * s * R)) * cut ≤ graph ∧ graph ≤ Real.exp (C * s * R) * cut := by
  intro g cut graph
  have hWeighted (a b : ℝ) (hSign : ∀ p ∈ seedMasterGraphTriangle s R, 0 < p.2 →
      0 ≤ b * (angularSliceDeriv E p + radialSliceDeriv F p + a * (E p + s * F p))) :
      (∫ r in (0 : ℝ)..R, (b * Real.exp (a * (s * r))) * E (0,r)) ≤
        (b * Real.exp (a * (s * R))) * graph := by
    let w (p : QuotientPoint) := b * Real.exp (a * (p.1 + s * p.2))
    let Ew (p : QuotientPoint) := w p * E p
    let Fw (p : QuotientPoint) := w p * F p
    have hw : ContDiff ℝ 1 w := by
      exact contDiff_const.mul ((contDiff_const.mul (contDiff_fst.add
        (contDiff_const.mul contDiff_snd))).exp)
    have hWeightedDiv (p : QuotientPoint) (hp : p ∈ seedMasterGraphTriangle s R) (hr : 0 < p.2) :
        0 ≤ angularSliceDeriv Ew p + radialSliceDeriv Fw p := by
      obtain ⟨he,hf⟩ := hRegular p hp hr
      have hwu : HasDerivAt (fun u => w (u,p.2)) (a * w p) p.1 := by
        refine (((((hasDerivAt_id' p.1).add_const (s * p.2)).const_mul a).exp).const_mul b).congr_deriv ?_
        dsimp only [w]
        ring
      have hwr : HasDerivAt (fun r => w (p.1,r)) (a * s * w p) p.2 := by
        refine ((((((hasDerivAt_id' p.2).const_mul s).const_add p.1).const_mul a).exp).const_mul b).congr_deriv ?_
        dsimp only [w]
        ring
      have hEu : angularSliceDeriv Ew p = a * w p * E p + w p * angularSliceDeriv E p :=
        (hwu.fun_mul (seedUpper_sliceU (he.differentiableAt one_ne_zero))).deriv
      have hFr : radialSliceDeriv Fw p = a * s * w p * F p + w p * radialSliceDeriv F p :=
        (hwr.fun_mul (seedUpper_sliceR (hf.differentiableAt one_ne_zero))).deriv
      rw [hEu,hFr,show a * w p * E p + w p * angularSliceDeriv E p +
        (a * s * w p * F p + w p * radialSliceDeriv F p) =
        Real.exp (a * (p.1 + s * p.2)) *
          (b * (angularSliceDeriv E p + radialSliceDeriv F p + a * (E p + s * F p))) by
          dsimp only [w]; ring]
      exact mul_nonneg (Real.exp_pos _).le (hSign p hp hr)
    have hCompare := seedMaster_graphFlux_mono hs hR Ew Fw (fun p => w p * E₀ p) (fun p => w p * F₀ p)
      (hw.continuous.continuousOn.mul hE₀) (hw.continuous.continuousOn.mul hF₀)
      (fun u hu => by rw [hAxis u hu,mul_zero])
      (fun p hp hr => by obtain ⟨he,hf⟩ := hMatch p hp hr; exact ⟨by rw [he],by rw [hf]⟩)
      (fun p hp hr => by obtain ⟨he,hf⟩ := hRegular p hp hr; exact ⟨hw.contDiffAt.mul he,hw.contDiffAt.mul hf⟩)
      hWeightedDiv
    have hGraphEq : (∫ r in (0 : ℝ)..R, Ew (g r,r) + s * Fw (g r,r)) =
        (b * Real.exp (a * (s * R))) * graph := by
      rw [show graph = ∫ r in (0 : ℝ)..R, E (g r,r) + s * F (g r,r) from rfl,← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have hg : g r + s * r = s * R := by dsimp only [g]; ring
      dsimp only [Ew,Fw,w]
      rw [hg]
      ring
    change (∫ r in (0 : ℝ)..R, Ew (0,r)) ≤ ∫ r in (0 : ℝ)..R, Ew (g r,r) + s * Fw (g r,r) at hCompare
    rw [hGraphEq] at hCompare
    simpa only [Ew,w,zero_add] using hCompare
  have hPlus : (∫ r in (0 : ℝ)..R, Real.exp (C * (s * r)) * E (0,r)) ≤
      Real.exp (C * (s * R)) * graph := by
    have h := hWeighted C 1 fun p hp hr => by
      rw [one_mul]
      linarith only [(abs_le.mp (hDiv p hp hr)).1]
    simpa only [one_mul] using h
  have hMinus : Real.exp ((-C) * (s * R)) * graph ≤
      ∫ r in (0 : ℝ)..R, Real.exp ((-C) * (s * r)) * E (0,r) := by
    have h := hWeighted (-C) (-1) fun p hp hr => by
      rw [neg_one_mul,neg_mul]
      linarith only [(abs_le.mp (hDiv p hp hr)).2]
    apply neg_le_neg_iff.mp
    simpa only [neg_mul,one_mul,intervalIntegral.integral_neg] using h
  have hCutInt : IntervalIntegrable (fun r => E (0,r)) volume 0 R := by
    have hCont : ContinuousOn (fun r => E₀ (0,r)) (Icc 0 R) := by
      refine hE₀.comp (continuous_const.prodMk continuous_id).continuousOn fun r hr => ?_
      simpa only [zero_mul] using seedMasterGraph_map_mem hs.le ⟨le_rfl,zero_le_one⟩ hr
    refine (hCont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc (0 : ℝ) R))] with r hr
    rw [uIoc_of_le hR.le] at hr
    have hPoint : (0,r) ∈ seedMasterGraphTriangle s R := by
      simpa only [zero_mul] using seedMasterGraph_map_mem hs.le ⟨le_rfl,zero_le_one⟩ ⟨hr.1.le,hr.2⟩
    exact (hMatch _ hPoint hr.1).1
  have hExp (a : ℝ) : Continuous (fun r : ℝ => Real.exp (a * (s * r))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
  have hCutPlus : cut ≤ ∫ r in (0 : ℝ)..R, Real.exp (C * (s * r)) * E (0,r) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le hCutInt
      (hCutInt.continuousOn_mul (hExp C).continuousOn)
    intro r hr
    have ha : 0 ≤ C * (s * r) := mul_nonneg hC (mul_nonneg hs.le hr.1.le)
    simpa only [Real.exp_zero,one_mul] using
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (hCut r ⟨hr.1,hr.2.le⟩)
  have hCutMinus : (∫ r in (0 : ℝ)..R, Real.exp ((-C) * (s * r)) * E (0,r)) ≤ cut := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le
      (hCutInt.continuousOn_mul (hExp (-C)).continuousOn) hCutInt
    intro r hr
    have ha : (-C) * (s * r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (mul_nonneg hs.le hr.1.le)
    simpa only [Real.exp_zero,one_mul] using
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (hCut r ⟨hr.1,hr.2.le⟩)
  have hCancelPlus : Real.exp (-(C * s * R)) * Real.exp (C * (s * R)) = 1 := by
    rw [← Real.exp_add,show -(C * s * R) + C * (s * R) = 0 by ring,Real.exp_zero]
  have hCancelMinus : Real.exp (C * s * R) * Real.exp ((-C) * (s * R)) = 1 := by
    rw [← Real.exp_add,show C * s * R + (-C) * (s * R) = 0 by ring,Real.exp_zero]
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (hCutPlus.trans hPlus) (Real.exp_pos (-(C * s * R))).le
    exact h.trans_eq (by rw [← mul_assoc,hCancelPlus,one_mul])
  · have h := mul_le_mul_of_nonneg_left (hMinus.trans hCutMinus) (Real.exp_pos (C * s * R)).le
    exact Eq.trans_le (by rw [← mul_assoc,hCancelMinus,one_mul]) h

end QG.Scalar.Laboratory
