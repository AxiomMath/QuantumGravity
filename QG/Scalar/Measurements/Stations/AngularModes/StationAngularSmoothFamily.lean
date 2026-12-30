import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTransport

/-! Joint smoothness of the angular operators and preservation of amplitude support. -/

noncomputable section

open Filter QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partial_joint_smooth {F : E → Function3}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (i : Axis) :
    ContDiff ℝ ∞ (fun q : E × Space3 => partialD (F q.1) i q.2) := by
  have hJoint : ContDiff ℝ ∞ (fun q : E × Space3 =>
      fderiv ℝ (Function.uncurry F) q (0, axis i)) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  convert hJoint using 1
  funext q
  have hSlice : HasFDerivAt (fun y : Space3 => (q.1, y))
      ((0 : Space3 →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Space3)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hDeriv := (hF.differentiable (by simp) q).hasFDerivAt.comp q.2 hSlice
  change (fderiv ℝ ((Function.uncurry F) ∘ fun y => (q.1, y)) q.2) (axis i) = _
  rw [hDeriv.fderiv, ContinuousLinearMap.comp_apply]
  simp

private theorem spatial_coord_smooth (i : Axis) :
    ContDiff ℝ ∞ (fun q : E × Space3 => q.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

theorem stationAngularSymbol_smooth {f : E → Function3}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun q : E × Space3 => stationAngularSymbol (f q.1) q.2) := by
  have hDeriv (i : Axis) := partial_joint_smooth hf i
  unfold stationAngularSymbol
  exact (ContDiff.sum fun i _ => (hDeriv i).pow 2).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      (((spatial_coord_smooth i).mul (spatial_coord_smooth k)).mul (hDeriv i)).mul (hDeriv k))

theorem stationAngularLaplace_smooth {A : E → Function3}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) :
    ContDiff ℝ ∞ (fun q : E × Space3 => QG.Scalar.Laboratory.angularLaplace (A q.1) q.2) := by
  have hFirst (i : Axis) := partial_joint_smooth hA i
  have hSecond (i k : Axis) :=
    partial_joint_smooth (F := fun e => partialD (A e) i) (hFirst i) k
  unfold QG.Scalar.Laboratory.angularLaplace grad2
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      ((spatial_coord_smooth i).mul (spatial_coord_smooth k)).mul (hSecond i k)).sub
      (ContDiff.sum fun i _ => hSecond i i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => (spatial_coord_smooth i).mul (hFirst i)))

theorem stationAngularTransport_smooth {A f : E → Function3}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun q : E × Space3 => stationAngularTransport (A q.1) (f q.1) q.2) := by
  have hDerivA (i : Axis) := partial_joint_smooth hA i
  have hDerivF (i : Axis) := partial_joint_smooth hf i
  unfold stationAngularTransport
  exact ((hA.mul (stationAngularLaplace_smooth hf)).add
    (ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
      ((spatial_coord_smooth i).mul (spatial_coord_smooth k)).mul
        (((hDerivA i).mul (hDerivF k)).add ((hDerivA k).mul (hDerivF i))))).sub
    (ContDiff.sum fun i _ => (contDiff_const.mul (hDerivA i)).mul (hDerivF i))

private theorem partial_support (A : Function3) (i : Axis) :
    tsupport (partialD A i) ⊆ tsupport A :=
  tsupport_fderiv_apply_subset ℝ (axis i)

theorem stationAngularLaplace_support (A : Function3) :
    tsupport (QG.Scalar.Laboratory.angularLaplace A) ⊆ tsupport A := by
  intro x hx
  by_contra hOff
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have hFirst (i : Axis) : partialD A i =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hi => hOff (partial_support A i hi)
  have hSecond (i k : Axis) : partialD (partialD A i) k =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hi =>
      hOff (partial_support A i (partial_support (partialD A i) k hi))
  filter_upwards [Filter.eventually_all.mpr hFirst,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hSecond i))] with y hy₁ hy₂
  simp [QG.Scalar.Laboratory.angularLaplace, grad2, hy₁, hy₂]

theorem stationAngularTransport_support (A f : Function3) :
    tsupport (stationAngularTransport A f) ⊆ tsupport A := by
  intro x hx
  by_contra hOff
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have hFirst (i : Axis) : partialD A i =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hi => hOff (partial_support A i hi)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hOff, Filter.eventually_all.mpr hFirst]
    with y hy hy₁
  simp [stationAngularTransport, hy, hy₁]

end QG.Scalar.Measurements.Stations
