import QG.Scalar.Measurements.Stations.Cells.StationRadialIngoing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Continuity and time differentiation of the incoming derivative, including at the axis. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def ingoingWindow (T : ℝ) : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 T

private def ingoingMeasure (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 T))

private def ingoingRadius (x : ℝ) (z : ℝ × ℝ) : ℝ := x*(1-z.1)+z.2

private def ingoingKernel (P : ℝ → ℝ) (x : ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv P (z.1*z.2/ingoingRadius x z) * ((1-z.1)*z.2/ingoingRadius x z)

private def ingoingIntegrand (P : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (p z : ℝ × ℝ) : ℝ :=
  ingoingKernel P p.2 z * g (p.1+(p.2*z.1+z.2),ingoingRadius p.2 z)

private theorem ingoingWindow_ae (T : ℝ) : ∀ᵐ z ∂ingoingMeasure T, z ∈ ingoingWindow T := by
  rw [ingoingMeasure,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem ingoing_ratios {T x : ℝ} {z : ℝ × ℝ} (hx : 0 ≤ x) (hz : z ∈ ingoingWindow T) :
    0 < ingoingRadius x z ∧ z.1*z.2/ingoingRadius x z ∈ Icc 0 1 ∧
      (1-z.1)*z.2/ingoingRadius x z ∈ Icc 0 1 := by
  have hθ : z.1 ∈ Ioc (0:ℝ) 1 := hz.1
  have hy : z.2 ∈ Ioc (0:ℝ) T := hz.2
  have hθ' : 0 ≤ 1-z.1 := sub_nonneg.mpr hθ.2
  have hRest : 0 ≤ x*(1-z.1) := mul_nonneg hx hθ'
  have hDen : 0 < ingoingRadius x z := add_pos_of_nonneg_of_pos hRest hy.1
  have hLower : z.2 ≤ ingoingRadius x z := le_add_of_nonneg_left hRest
  have hθ'' : 1-z.1 ≤ 1 := sub_le_self _ hθ.1.le
  refine ⟨hDen,⟨div_nonneg (mul_nonneg hθ.1.le hy.1.le) hDen.le, ?_⟩,
    ⟨div_nonneg (mul_nonneg hθ' hy.1.le) hDen.le, ?_⟩⟩
  · exact (div_le_one hDen).mpr ((mul_le_of_le_one_left hy.1.le hθ.2).trans hLower)
  · exact (div_le_one hDen).mpr ((mul_le_of_le_one_left hy.1.le hθ'').trans hLower)

private theorem ingoingIntegrand_continuous {P : ℝ → ℝ} {T : ℝ}
    (hP : Continuous (deriv P)) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ingoingIntegrand P g q.1 q.2)
      ((univ ×ˢ Ici 0) ×ˢ ingoingWindow T) := by
  let d (q : (ℝ × ℝ) × (ℝ × ℝ)) := ingoingRadius q.1.2 q.2
  have hd : Continuous d := by dsimp only [d,ingoingRadius]; fun_prop
  have hn : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1*q.2.2) := by fun_prop
  have hm : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (1-q.2.1)*q.2.2) := by fun_prop
  have hDen (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ (univ ×ˢ Ici 0) ×ˢ ingoingWindow T) :
      d q ≠ 0 := (ingoing_ratios hq.1.2 hq.2).1.ne'
  have hEval : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      g (q.1.1+(q.1.2*q.2.1+q.2.2),d q)) := by fun_prop
  exact ((hP.comp_continuousOn (hn.continuousOn.div hd.continuousOn hDen)).mul
    (hm.continuousOn.div hd.continuousOn hDen)).mul hEval.continuousOn

private theorem ingoingIntegrand_bound {P : ℝ → ℝ} {T : ℝ} (hP : Continuous (deriv P))
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, ∀ (p z : ℝ × ℝ), 0 ≤ p.2 → z ∈ ingoingWindow T → ‖ingoingIntegrand P g p z‖ ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hP.norm.continuousOn
  obtain ⟨N,hN⟩ := hg.bounded_above_of_compact_support hc
  have hPBound (w : ℝ) (hw : w ∈ Icc 0 1) : ‖deriv P w‖ ≤ M := hM ⟨w,hw,rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hPBound 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨M*N, fun p z hp hz => ?_⟩
  obtain ⟨_,hn,hm⟩ := ingoing_ratios hp hz
  have hm' : ‖(1-z.1)*z.2/ingoingRadius p.2 z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hm.1]
    exact hm.2
  dsimp only [ingoingIntegrand,ingoingKernel]
  rw [norm_mul,norm_mul,← mul_one M]
  exact mul_le_mul (mul_le_mul (hPBound _ hn) hm' (norm_nonneg _) hM0)
    (hN _) (norm_nonneg _) (mul_nonneg hM0 zero_le_one)

private theorem ingoingIntegrand_measurable {P : ℝ → ℝ} {T : ℝ} {g : ℝ × ℝ → ℝ}
    (hJoint : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ingoingIntegrand P g q.1 q.2)
      ((univ ×ˢ Ici 0) ×ˢ ingoingWindow T)) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    AEStronglyMeasurable (ingoingIntegrand P g p) (ingoingMeasure T) := by
  rw [ingoingMeasure,Measure.prod_restrict]
  exact (hJoint.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨⟨mem_univ _,hp⟩,hz⟩)).aestronglyMeasurable
    (measurableSet_Ioc.prod measurableSet_Ioc)

private theorem stationRadialIngoing_eq_integral {P : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hi : Integrable (ingoingIntegrand P g p) (ingoingMeasure T)) :
    stationRadialIngoing P T g p =
      -((∫ z, ingoingIntegrand P g p z ∂ingoingMeasure T) +
        ∫ y in Ioc 0 T, g (p.1+y,p.2+y))/2 := by
  unfold stationRadialIngoing
  simp only [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hT.le]
  rw [ingoingMeasure,integral_prod _ hi]
  rfl

theorem stationRadialIngoing_continuous {P : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hP : Continuous (deriv P)) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ContinuousOn (stationRadialIngoing P T g) (univ ×ˢ Ici 0) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Ici 0
  let μ := ingoingMeasure T
  let : IsFiniteMeasure μ := by dsimp only [μ,ingoingMeasure]; infer_instance
  have hJoint := ingoingIntegrand_continuous (T := T) hP hg
  obtain ⟨C,hC⟩ := ingoingIntegrand_bound (T := T) hP hg hc
  have hMeas (p : ℝ × ℝ) (hp : p ∈ S) : AEStronglyMeasurable (ingoingIntegrand P g p) μ :=
    ingoingIntegrand_measurable hJoint hp.2
  have hBound (p : ℝ × ℝ) (hp : p ∈ S) : ∀ᵐ z ∂μ, ‖ingoingIntegrand P g p z‖ ≤ C :=
    (ingoingWindow_ae T).mono fun z hz => hC p z hp.2 hz
  have hConst : Integrable (fun _ => C) μ := integrable_const _
  have hProd : ContinuousOn (fun p => ∫ z, ingoingIntegrand P g p z ∂μ) S :=
    continuousOn_of_dominated hMeas hBound hConst
      ((ingoingWindow_ae T).mono fun z hz => hJoint.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,hz⟩))
  obtain ⟨N,hN⟩ := hg.bounded_above_of_compact_support hc
  have hTrace : Continuous (fun p : ℝ × ℝ => ∫ y in Ioc 0 T, g (p.1+y,p.2+y)) := by
    refine continuous_of_dominated (bound := fun _ : ℝ => N) ?_ ?_ (integrable_const _) ?_
    · intro p
      have h : Continuous (fun y => g (p.1+y,p.2+y)) := by fun_prop
      exact h.aestronglyMeasurable
    · exact fun p => Eventually.of_forall fun y => hN (p.1+y,p.2+y)
    · refine Eventually.of_forall fun y => ?_
      fun_prop
  exact ((hProd.add hTrace.continuousOn).neg.div_const 2).congr fun p hp =>
    stationRadialIngoing_eq_integral hT (hConst.mono' (hMeas p hp) (hBound p hp))

theorem stationRadialIngoing_deriv {P : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hP : Continuous (deriv P)) {g k : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g)
    (hk : Continuous k) (hd : HasCompactSupport k)
    (he : ∀ t x : ℝ, HasDerivAt (fun s => g (s,x)) (k (t,x)) t)
    (t x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun s => stationRadialIngoing P T g (s,x)) (stationRadialIngoing P T k (t,x)) t := by
  let μ := ingoingMeasure T
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let : IsFiniteMeasure μ := by dsimp only [μ,ingoingMeasure]; infer_instance
  have hgJoint := ingoingIntegrand_continuous (T := T) hP hg
  have hkJoint := ingoingIntegrand_continuous (T := T) hP hk
  obtain ⟨C,hC⟩ := ingoingIntegrand_bound (T := T) hP hg hc
  obtain ⟨D,hD⟩ := ingoingIntegrand_bound (T := T) hP hk hd
  have hgMeas (s : ℝ) : AEStronglyMeasurable (ingoingIntegrand P g (s,x)) μ :=
    ingoingIntegrand_measurable hgJoint hx
  have hkMeas : AEStronglyMeasurable (ingoingIntegrand P k (t,x)) μ :=
    ingoingIntegrand_measurable hkJoint hx
  have hgInt (s : ℝ) : Integrable (ingoingIntegrand P g (s,x)) μ :=
    (integrable_const C).mono' (hgMeas s) ((ingoingWindow_ae T).mono fun z hz => hC (s,x) z hx hz)
  have hProd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := univ) (x₀ := t) (F := fun s => ingoingIntegrand P g (s,x))
    (F' := fun s => ingoingIntegrand P k (s,x)) (bound := fun _ => D)
    univ_mem (Eventually.of_forall hgMeas) (hgInt t) hkMeas
    ((ingoingWindow_ae T).mono fun z hz s _ => hD (s,x) z hx hz) (integrable_const _)
    (Eventually.of_forall fun z s _ => by
      have hShift := (hasDerivAt_id' s).add_const (x*z.1+z.2)
      have hComp := (he (s+(x*z.1+z.2)) (ingoingRadius x z)).comp s hShift
      simpa only [ingoingIntegrand,Function.comp_def,mul_one] using
        hComp.const_mul (ingoingKernel P x z))
  obtain ⟨N,hN⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨M,hM⟩ := hk.bounded_above_of_compact_support hd
  have hgTrace (s : ℝ) : AEStronglyMeasurable (fun y => g (s+y,x+y)) ν := by
    have h : Continuous (fun y => g (s+y,x+y)) := by fun_prop
    exact h.aestronglyMeasurable
  have hkTrace : AEStronglyMeasurable (fun y => k (t+y,x+y)) ν := by
    have h : Continuous (fun y => k (t+y,x+y)) := by fun_prop
    exact h.aestronglyMeasurable
  have hgTraceInt : Integrable (fun y => g (t+y,x+y)) ν :=
    (integrable_const N).mono' (hgTrace t) (Eventually.of_forall fun y => hN (t+y,x+y))
  have hTrace := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (s := univ) (x₀ := t) (F := fun s y => g (s+y,x+y)) (F' := fun s y => k (s+y,x+y))
    (bound := fun _ => M) univ_mem (Eventually.of_forall hgTrace) hgTraceInt hkTrace
    (Eventually.of_forall fun y s _ => hM (s+y,x+y)) (integrable_const _)
    (Eventually.of_forall fun y s _ => by
      simpa only [Function.comp_def,mul_one] using (he (s+y) (x+y)).comp s ((hasDerivAt_id' s).add_const y))
  have h := (hProd.2.add hTrace.2).neg.div_const 2
  rw [← stationRadialIngoing_eq_integral hT hProd.1] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    stationRadialIngoing_eq_integral hT (hgInt s))

end QG.Scalar.Measurements.Stations
