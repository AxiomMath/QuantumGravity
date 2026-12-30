import QG.Scalar.Measurements.Stations.InteriorDerivatives

/-! The actual parameter derivatives of ordered spacetime jets. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null

set_option autoImplicit false

private theorem d4_eq_joint_partial {F : Param → Function4} {a : Param × Four}
    (hF : DifferentiableAt ℝ (fun q : Param × Four => F q.1 q.2) a) (i : Index) :
    d4 (F a.1) i a.2 = fderiv ℝ (fun q : Param × Four => F q.1 q.2) a (0, unit4 i) := by
  have hSlice : HasFDerivAt (fun p : Four => (a.1, p))
      (ContinuousLinearMap.inr ℝ Param Four) a.2 :=
    (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2)
  exact DFunLike.congr_fun (hF.hasFDerivAt.comp a.2 hSlice).fderiv (unit4 i)

/-- Ordered spacetime differentiation preserves the ambient joint
smoothness of the original parameterized field. -/
theorem jet4_contDiffAt_joint {F : Param → Function4} {a : Param × Four}
    (hF : ContDiffAt ℝ ∞ (fun q : Param × Four => F q.1 q.2) a) (js : List Index) :
    ContDiffAt ℝ ∞ (fun q : Param × Four => jet4 (F q.1) js q.2) a := by
  induction js with
  | nil => exact hF
  | cons i js ih =>
    change ContDiffAt ℝ ∞ (fun q : Param × Four => d4 (jet4 (F q.1) js) i q.2) a
    have hD := (ih.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0, unit4 i) : Param × Four)))
    have hOne : ContDiffAt ℝ 1 (fun q : Param × Four => jet4 (F q.1) js q.2) a :=
      ih.of_le (by simp)
    apply hD.congr_of_eventuallyEq
    filter_upwards [hOne.eventually (by simp)] with q hq
    exact d4_eq_joint_partial (F := fun θ => jet4 (F θ) js) (hq.differentiableAt (by simp)) i

private theorem parameter_slice_hasFDerivAt {J : Param → Function4} {a : Param × Four}
    (hJ : DifferentiableAt ℝ (fun q : Param × Four => J q.1 q.2) a) :
    HasFDerivAt (fun θ => J θ a.2)
      ((fderiv ℝ (fun q : Param × Four => J q.1 q.2) a).comp
        (ContinuousLinearMap.inl ℝ Param Four)) a.1 := by
  have hSlice : HasFDerivAt (fun θ : Param => (θ, a.2))
      (ContinuousLinearMap.inl ℝ Param Four) a.1 :=
    (hasFDerivAt_id a.1).prodMk (hasFDerivAt_const a.2 a.1)
  exact hJ.hasFDerivAt.comp a.1 hSlice

/-- The parameter derivative of the literal spacetime jet is the joint
derivative of that jet restricted to the parameter factor. -/
theorem jet4_parameter_hasFDerivAt {F : Param → Function4} {a : Param × Four}
    (hF : ContDiffAt ℝ ∞ (fun q : Param × Four => F q.1 q.2) a) (js : List Index) :
    HasFDerivAt (fun θ => jet4 (F θ) js a.2)
      ((fderiv ℝ (fun q : Param × Four => jet4 (F q.1) js q.2) a).comp
        (ContinuousLinearMap.inl ℝ Param Four)) a.1 :=
  parameter_slice_hasFDerivAt (J := fun θ => jet4 (F θ) js)
    ((jet4_contDiffAt_joint hF js).differentiableAt (by simp))

/-- Local ambient smoothness at every parameter-observation pair gives
joint continuity of the actual partial derivative on that product. -/
theorem parameterDerivativeOn_jet4_of_contDiffAt {F : Param → Function4} {S : Set Param} {K : Set Four}
    (hF : ∀ a ∈ S ×ˢ K, ContDiffAt ℝ ∞ (fun q : Param × Four => F q.1 q.2) a)
    (js : List Index) : ParameterDerivativeOn S K (fun θ => jet4 (F θ) js) := by
  refine ⟨fun θ hθ p hp => (jet4_parameter_hasFDerivAt (hF (θ, p) ⟨hθ, hp⟩) js).differentiableAt, ?_⟩
  intro a ha
  let J (θ : Param) := jet4 (F θ) js
  have hJ : ContDiffAt ℝ ∞ (fun q : Param × Four => J q.1 q.2) a :=
    jet4_contDiffAt_joint (hF a ha) js
  have hOne : ContDiffAt ℝ 1 (fun q : Param × Four => J q.1 q.2) a := hJ.of_le (by simp)
  have hDeriv := (hJ.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ Param Four))
  apply ContinuousAt.continuousWithinAt
  apply hDeriv.continuousAt.congr_of_eventuallyEq
  filter_upwards [hOne.eventually (by simp)] with q hq
  exact (parameter_slice_hasFDerivAt (J := J) (hq.differentiableAt (by simp))).fderiv

end QG.Scalar.Measurements.Stations
