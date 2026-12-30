import QG.Scalar.Measurements.Stations.Cells.StationRadialIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Continuity of the characteristic integral on the closed radial strip. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialInner (P : ℝ → ℝ) (T L : ℝ) (h : ℝ × ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..T, P (θ*y/(x*(1-θ)+y)) * Real.exp (-L*(x*θ+y)) *
      h (t+(x*θ+y),x*(1-θ)+y)

private theorem stationRadialInner_properties {P : ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hP : Continuous P) (h : (ℝ × ℝ) →ᵇ ℝ) :
    (ContinuousOn (fun q : (ℝ × ℝ) × ℝ => stationRadialInner P T L h q.1.1 q.1.2 q.2)
      ((univ ×ˢ Ici 0) ×ˢ Icc 0 1) ∧
    ∀ t x θ : ℝ, 0 ≤ x → θ ∈ Icc 0 1 →
      IntervalIntegrable (fun y => P (θ*y/(x*(1-θ)+y)) * Real.exp (-L*(x*θ+y)) *
        h (t+(x*θ+y),x*(1-θ)+y)) volume 0 T) ∧
    ∃ M : ℝ, ∀ q : (ℝ × ℝ) × ℝ, q ∈ (univ ×ˢ Ici 0) ×ˢ Icc 0 1 →
      ‖stationRadialInner P T L h q.1.1 q.1.2 q.2‖ ≤ M := by
  let S : Set ((ℝ × ℝ) × ℝ) := (univ ×ˢ Ici 0) ×ˢ Icc 0 1
  let f (q : (ℝ × ℝ) × ℝ) (y : ℝ) :=
    P (q.2*y/(q.1.2*(1-q.2)+y)) * Real.exp (-L*(q.1.2*q.2+y)) *
      h (q.1.1+(q.1.2*q.2+y),q.1.2*(1-q.2)+y)
  have hRest (q : (ℝ × ℝ) × ℝ) (hq : q ∈ S) : 0 ≤ q.1.2*(1-q.2) :=
    mul_nonneg hq.1.2 (sub_nonneg.mpr hq.2.2)
  have hDen (q : (ℝ × ℝ) × ℝ) (hq : q ∈ S) (y : ℝ) (hy : y ∈ Ioc 0 T) :
      0 < q.1.2*(1-q.2)+y := add_pos_of_nonneg_of_pos (hRest q hq) hy.1
  have hJoint : ContinuousOn (fun z : ((ℝ × ℝ) × ℝ) × ℝ => f z.1 z.2) (S ×ˢ Ioc 0 T) := by
    let s (z : ((ℝ × ℝ) × ℝ) × ℝ) := z.1.1.2*z.1.2+z.2
    let r (z : ((ℝ × ℝ) × ℝ) × ℝ) := z.1.1.2*(1-z.1.2)+z.2
    have hs : Continuous s := by dsimp only [s]; fun_prop
    have hr : Continuous r := by dsimp only [r]; fun_prop
    have hNum : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.2*z.2) := by fun_prop
    have hFrac : ContinuousOn (fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.2*z.2/r z)
        (S ×ˢ Ioc 0 T) :=
      hNum.continuousOn.div hr.continuousOn (fun z hz => (hDen z.1 hz.1 z.2 hz.2).ne')
    have hExp : Continuous (fun z => Real.exp (-L*s z)) :=
      Real.continuous_exp.comp (continuous_const.mul hs)
    have hTime : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => z.1.1.1) := by fun_prop
    have hEval : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => h (z.1.1.1+s z,r z)) :=
      h.continuous.comp ((hTime.add hs).prodMk hr)
    exact ((hP.comp_continuousOn hFrac).mul hExp.continuousOn).mul hEval.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hP.norm.continuousOn
  have hPBound (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖P u‖ ≤ M := hM ⟨u,hu,rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (P 0)).trans (hPBound 0 ⟨le_rfl,zero_le_one⟩)
  have hBound (q : (ℝ × ℝ) × ℝ) (hq : q ∈ S) (y : ℝ) (hy : y ∈ Ioc 0 T) :
      ‖f q y‖ ≤ M * ‖h‖ := by
    have hArg : q.2*y/(q.1.2*(1-q.2)+y) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hq.2.1 hy.1.le) (hDen q hq y hy).le,
        (div_le_one (hDen q hq y hy)).mpr
          ((mul_le_of_le_one_left hy.1.le hq.2.2).trans (le_add_of_nonneg_left (hRest q hq)))⟩
    have hExp : ‖Real.exp (-L*(q.1.2*q.2+y))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL)
        (add_nonneg (mul_nonneg hq.1.2 hq.2.1) hy.1.le)
    dsimp only [f]
    rw [norm_mul,norm_mul,← mul_one M]
    exact mul_le_mul (mul_le_mul (hPBound _ hArg) hExp (norm_nonneg _) hM0)
      (h.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg hM0 zero_le_one)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have hMeas (q : (ℝ × ℝ) × ℝ) (hq : q ∈ S) : AEStronglyMeasurable (f q) μ :=
    (hJoint.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hq,hy⟩)).aestronglyMeasurable measurableSet_Ioc
  have hAe (q : (ℝ × ℝ) × ℝ) (hq : q ∈ S) : ∀ᵐ y ∂μ, ‖f q y‖ ≤ M * ‖h‖ :=
    (ae_restrict_mem measurableSet_Ioc).mono (hBound q hq)
  have hConst : Integrable (fun _ : ℝ => M * ‖h‖) μ := integrable_const _
  refine ⟨⟨?_,?_⟩, M * ‖h‖ * T, ?_⟩
  · simp only [stationRadialInner,intervalIntegral.integral_of_le hT.le]
    change ContinuousOn (fun q => ∫ y, f q y ∂μ) S
    exact continuousOn_of_dominated hMeas hAe hConst
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
        hJoint.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hq => ⟨hq,hy⟩))
  · intro t x θ hx hθ
    have hq : ((t,x),θ) ∈ S := ⟨⟨mem_univ _,hx⟩,hθ⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hConst.mono' (hMeas _ hq) (hAe _ hq))
  · intro q hq
    have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f q) (a := 0) (b := T) (C := M * ‖h‖)
      (fun y hy => hBound q hq y (by rwa [uIoc_of_le hT.le] at hy))
    change ‖∫ y in (0:ℝ)..T, f q y‖ ≤ _
    simpa only [sub_zero,abs_of_pos hT] using hNorm

/-- The inner integral is continuous up to zero parameter radius because
the kernel denominator stays positive at positive integration radius. -/
theorem stationRadialInner_continuous {P : ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hP : Continuous P) (h : (ℝ × ℝ) →ᵇ ℝ) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => stationRadialInner P T L h q.1.1 q.1.2 q.2)
      ((univ ×ˢ Ici 0) ×ˢ Icc 0 1) ∧
    ∀ t x θ : ℝ, 0 ≤ x → θ ∈ Icc 0 1 →
      IntervalIntegrable (fun y => P (θ*y/(x*(1-θ)+y)) * Real.exp (-L*(x*θ+y)) *
        h (t+(x*θ+y),x*(1-θ)+y)) volume 0 T :=
  (stationRadialInner_properties hT hL hP h).1

theorem stationRadialIntegral_continuous {P : ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (hP : Continuous P) (R : ℝ) (h : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (stationRadialIntegral P R T L h) := by
  let x (p : ℝ × ℝ) := stationRadialRadius R p.2
  let f (p : ℝ × ℝ) (a : ℝ) := stationRadialInner P T L h p.1 (x p) a
  have hx : Continuous x := continuous_const.max (continuous_snd.min continuous_const)
  have hx0 (p : ℝ × ℝ) : 0 ≤ x p := le_max_left _ _
  obtain ⟨⟨hInner,_⟩,M,hM⟩ := stationRadialInner_properties hT hL hP h
  have hMap : Continuous (fun z : (ℝ × ℝ) × ℝ => ((z.1.1,x z.1),z.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk (hx.comp continuous_fst)).prodMk continuous_snd
  have hJoint : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => f z.1 z.2) (univ ×ˢ Icc 0 1) :=
    hInner.comp hMap.continuousOn (fun z hz => ⟨⟨mem_univ _,hx0 z.1⟩,hz.2⟩)
  have hOuter : Continuous (fun p => ∫ a in (0:ℝ)..1, f p a) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
    · intro p
      exact ((hJoint.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ha => ⟨mem_univ _,ha⟩)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro p
      exact (ae_restrict_mem measurableSet_Ioc).mono fun a ha =>
        hM ((p.1,x p),a) ⟨⟨mem_univ _,hx0 p⟩,Ioc_subset_Icc_self ha⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ha =>
        hJoint.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _,Ioc_subset_Icc_self ha⟩)
  exact hx.mul hOuter

end QG.Scalar.Measurements.Stations
