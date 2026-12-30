import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

/-! Differentiating scalar and gradient rim reads in the two quotient directions. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularJoint_continuous angularSection_continuous
  from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem flatFaceSolid_hasFDerivAt {f : QuotientPoint × Space3 → ℝ} {a : QuotientPoint}
    (hf : ∀ n : Angle, ContDiffAt ℝ 1 f (a,n.val)) :
    HasFDerivAt (fun q => ∫ n : Angle, f (q,n.val) ∂solid)
      (∫ n : Angle, (fderiv ℝ f (a,n.val)).comp
        (ContinuousLinearMap.inl ℝ QuotientPoint Space3) ∂solid) a := by
  let A : Set (QuotientPoint × Space3) := {p | ContDiffAt ℝ 1 f p}
  let P (p : QuotientPoint × Angle) : QuotientPoint × Space3 := (p.1,p.2.val)
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hp =>
    (show ContDiffAt ℝ 1 f _ from hp).eventually (by simp)
  have hP : Continuous P := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hSub : ({a} : Set QuotientPoint) ×ˢ (univ : Set Angle) ⊆ P ⁻¹' A := by
    rintro ⟨q,n⟩ ⟨hq,_⟩
    have he : q = a := hq
    subst q
    exact hf n
  obtain ⟨U,V,hU,_,h0,hUV,hUA⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hA.preimage hP) hSub
  have hSmooth (q : QuotientPoint) (hq : q ∈ U) (n : Angle) : ContDiffAt ℝ 1 f (q,n.val) :=
    hUA (show (q,n) ∈ U ×ˢ V from ⟨hq,hUV (mem_univ n)⟩)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 rfl))
  let K := closedBall a (ε / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hN : K ∈ 𝓝 a := closedBall_mem_nhds _ (by positivity)
  let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let d (p : QuotientPoint × Space3) := (fderiv ℝ f p).comp J
  have hC (q : QuotientPoint) (hq : q ∈ U) (n : Angle) : ContinuousAt d (q,n.val) :=
    ((hSmooth q hq n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const |>.continuousAt
  have hF (q : QuotientPoint) (hq : q ∈ U) (n : Angle) : ContinuousAt f (q,n.val) :=
    (hSmooth q hq n).continuousAt
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set Angle))).exists_bound_of_continuousOn
    (angularJoint_continuous fun q hq n => hC q (hKU hq) n)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := K) (bound := fun _ => B)
    hN (mem_of_superset hN fun q hq => (angularSection_continuous hF (hKU hq)).aestronglyMeasurable)
    ((angularSection_continuous hF (h0 rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((angularSection_continuous hC (h0 rfl)).aestronglyMeasurable)
    (ae_of_all _ fun n q hq => hB (q,n) ⟨hq,mem_univ _⟩) (integrable_const B)
    (ae_of_all _ fun n q hq => ?_)
  have hIn : HasFDerivAt (fun c : QuotientPoint => (c,n.val)) J q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const n.val q)
  exact ((hSmooth q (hKU hq) n).differentiableAt one_ne_zero).hasFDerivAt.comp q hIn


/-- A fixed smooth linear angular weight commutes with a derivative in either quotient
direction, for the finite solid-angle measure. -/
theorem flatFaceSolid_weighted_fderiv_apply {J : QuotientPoint × Space3 → Four}
    (w : Space3 → Four →L[ℝ] ℝ) {a : QuotientPoint}
    (hw : ∀ n : Angle, ContDiffAt ℝ 1 w n.val)
    (hJ : ∀ n : Angle, ContDiffAt ℝ 1 J (a,n.val))
    (K : Angle → QuotientPoint →L[ℝ] Four)
    (hK : ∀ n : Angle, HasFDerivAt (fun q => J (q,n.val)) (K n) a) (e : QuotientPoint) :
    fderiv ℝ (fun q => ∫ n : Angle, w n.val (J (q,n.val)) ∂solid) a e =
      ∫ n : Angle, w n.val (K n e) ∂solid := by
  let F (p : QuotientPoint × Space3) := w p.2 (J p)
  let I := ContinuousLinearMap.inl ℝ QuotientPoint Space3
  let L (n : Angle) := (fderiv ℝ F (a,n.val)).comp I
  have hF (n : Angle) : ContDiffAt ℝ 1 F (a,n.val) :=
    ((hw n).comp (a,n.val) contDiffAt_snd).clm_apply (hJ n)
  have hI (n : Angle) : HasFDerivAt (fun q : QuotientPoint => (q,n.val)) I a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const n.val a)
  have hL (n : Angle) : L n = (w n.val).comp (K n) :=
    (((hF n).differentiableAt one_ne_zero).hasFDerivAt.comp a (hI n)).unique
      ((w n.val).hasFDerivAt.comp a (hK n))
  have hC : Continuous L := continuous_iff_continuousAt.mpr fun n => by
    have hN : ContinuousAt (fun n : Angle => (a,n.val)) n :=
      (continuous_const.prodMk continuous_subtype_val).continuousAt
    have hAt : ContinuousAt (fun p => (fderiv ℝ F p).comp I) (a,n.val) :=
      (((hF n).fderiv_right (m := 0) (by simp)).clm_comp contDiffAt_const).continuousAt
    exact hAt.comp (f := fun n : Angle => (a,n.val)) hN
  have hLint : Integrable L solid :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd := flatFaceSolid_hasFDerivAt hF
  change HasFDerivAt (fun q => ∫ n : Angle, w n.val (J (q,n.val)) ∂solid)
    (∫ n : Angle, L n ∂solid) a at hd
  rw [hd.fderiv,ContinuousLinearMap.integral_apply hLint]
  exact integral_congr_ae (.of_forall fun n => congrArg (fun T : QuotientPoint →L[ℝ] ℝ => T e) (hL n))

end QG.Scalar.Laboratory
