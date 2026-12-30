import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor

/-! Radial derivatives of the actual signed focusing variations. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private smooth_scalar_line from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor

/-- The symmetric tangent trace-free matrix fiber at an observing direction. -/
def FocusingTensorFiber (n : Angle) (A : Mat3) : Prop :=
  A.IsSymm ∧ Project n.val * A = A ∧ A * Project n.val = A ∧ A.trace = 0

private theorem radialVariation_from_extension {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (F : ℝ → Space3 → ℝ → V) (E : ℝ × Space3 × ℝ → V)
    (hE : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 B,
      ContDiffAt ℝ 3 E p)
    (hMatch : ∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ t ∈ Ioo 0 (B+η),
      E (a,n.val,t) = F a n.val t)
    (t : ℝ) (ht : t ∈ Ioc 0 B) :
    let D := fun (n : Angle) r => deriv (fun a => F a n.val r) 0
    (∀ n : Angle, DifferentiableAt ℝ (D n) t) ∧ Continuous (fun n => deriv (D n) t) := by
  intro D
  let v : ℝ × Space3 × ℝ := (1,0,0)
  let d : ℝ × Space3 × ℝ := (0,0,1)
  let A (p : ℝ × Space3 × ℝ) := fderiv ℝ E p v
  have hZero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith,hρ⟩
  have hExt (n : Angle) : ContDiffAt ℝ 3 E (0,n.val,t) :=
    hE _ ⟨Ioo_subset_Icc_self hZero,n.property,Ioc_subset_Icc_self ht⟩
  have hA (n : Angle) : ContDiffAt ℝ 2 A (0,n.val,t) :=
    ((hExt n).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hDerivative (n : Angle) : HasDerivAt (D n) (fderiv ℝ A (0,n.val,t) d) t := by
    have hLine : HasDerivAt (fun r : ℝ => (0,n.val,r)) d t :=
      (hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_const t n.val).prodMk (hasDerivAt_id' t))
    have hNear : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 3 E (0,n.val,r) :=
      hLine.continuousAt.tendsto.eventually ((hExt n).eventually (by norm_num))
    have ht' : t ∈ Ioo 0 (B+η) := ⟨ht.1,by linarith [ht.2]⟩
    have hAt := smooth_scalar_line ((hA n).differentiableAt (by norm_num)) hLine rfl
    apply hAt.congr_of_eventuallyEq
    filter_upwards [hNear,isOpen_Ioo.mem_nhds ht'] with r hrE hr
    have hAmp : HasDerivAt (fun a : ℝ => (a,n.val,r)) v 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (n.val,r))
    have h := smooth_scalar_line (hrE.differentiableAt (by norm_num)) hAmp rfl
    apply (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hZero] with a ha
    exact (hMatch a ha n r hr).symm
  refine ⟨fun n => (hDerivative n).differentiableAt, ?_⟩
  simp_rw [(hDerivative _).deriv]
  refine continuous_iff_continuousAt.mpr fun n => ?_
  have hSlice : ContinuousAt (fun m : Angle => ((0 : ℝ),m.val,t)) n :=
    continuousAt_const.prodMk (continuous_subtype_val.continuousAt.prodMk continuousAt_const)
  exact (((hA n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt.comp
    (f := fun m : Angle => ((0 : ℝ),m.val,t)) hSlice

private theorem FocusingTensorFiber.of_hasDerivAt (n : Angle) {C : ℝ → Mat3}
    {t : ℝ} {D : Mat3} (hC : HasDerivAt C D t)
    (hNear : ∀ᶠ r in 𝓝 t, FocusingTensorFiber n (C r)) : FocusingTensorFiber n D := by
  let e : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let entry (i j : Axis) : Mat3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
  have hV (i j : Axis) : HasDerivAt (fun r => C r i j) (D i j) t :=
    (entry i j).hasFDerivAt.comp_hasDerivAt t hC
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    exact ((hV j i).congr_of_eventuallyEq (hNear.mono fun r hr => hr.1.apply j i)).unique (hV i j)
  · ext i j
    have hP : HasDerivAt (fun r => (Project n.val * C r) i j) ((Project n.val * D) i j) t := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (hV k j).const_mul _
    exact (hP.congr_of_eventuallyEq (hNear.mono fun r hr =>
      (congrArg (fun M : Mat3 => M i j) hr.2.1).symm)).unique (hV i j)
  · ext i j
    have hP : HasDerivAt (fun r => (C r * Project n.val) i j) ((D * Project n.val) i j) t := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (hV i k).mul_const _
    exact (hP.congr_of_eventuallyEq (hNear.mono fun r hr =>
      (congrArg (fun M : Mat3 => M i j) hr.2.2.1).symm)).unique (hV i j)
  · have hTr : HasDerivAt (fun r => (C r).trace) D.trace t := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact HasDerivAt.fun_sum fun i _ => hV i i
    exact (hTr.congr_of_eventuallyEq (hNear.mono fun r hr => hr.2.2.2.symm)).unique
      (hasDerivAt_const _ _)

set_option maxHeartbeats 600000 in
/-- For the regular original signed rays, the radial derivative of the signed
shape variation is continuous in angle and belongs pointwise to the original
symmetric tangent trace-free fiber at every interior positive radius. -/
theorem weakBundle_shapeRadialVariation_fiber {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    (hRays : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O)
    (hMetric : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      metricPath c e.lift (e.flow (p.1.1 • toEnergy c f)) (U p.1.1 p.1.2 p.2) i j) O)
    (t : ℝ) (ht : t ∈ Ioo 0 I.B) :
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
    let A := fun (n : Angle) r => deriv (fun a => shape (g a) (U a) n.val r) 0
    (∀ n : Angle, DifferentiableAt ℝ (A n) t) ∧ Continuous (fun n => deriv (A n) t) ∧
      ∀ n : Angle, FocusingTensorFiber n (deriv (A n) t) := by
  intro g A
  obtain ⟨⟨ρ,hρ,_,T,hT,hMatch⟩,_,_,_⟩ :=
    weakBundle_focusing_of_regular_rays hBundle hε hη hO hBox hRays hMetric
  obtain ⟨hDiff,hCont⟩ := radialVariation_from_extension hρ hη
    (fun a n r => shape (g a) (U a) n r) T hT hMatch t (Ioo_subset_Ioc_self ht)
  refine ⟨hDiff,hCont,fun n => FocusingTensorFiber.of_hasDerivAt n (hDiff n).hasDerivAt ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  obtain ⟨hSym,hLeft,hRight,hTrace,_⟩ := weakBundle_shapeVariation_transverse_traceFree
    hBundle hf hε hη hO hBox hRays hMetric n r (Ioo_subset_Ioc_self hr)
  exact ⟨hSym,hLeft,hRight,hTrace⟩

end QG.Scalar.Laboratory
