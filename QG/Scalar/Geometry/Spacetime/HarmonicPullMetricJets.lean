import QG.Scalar.Geometry.Spacetime.HarmonicPatchData

/-! The derivatives of a pulled metric at a coordinate slice. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel Gauge

private theorem slice_inclusion_deriv (t : ℝ) (r : Space3) :
    HasFDerivAt (fun w : Space3 => (t,w))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
  (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)

private theorem time_inclusion_deriv (r : Space3) (t : ℝ) :
    HasDerivAt (fun w : ℝ => (w,r)) ((1,0) : Four) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t r)

private theorem hasDerivAt_metricPair_raw {g : ℝ → Tensor} {v w : ℝ → Four}
    {D : Tensor} {dv dw : Four} {t : ℝ}
    (hD : ∀ i j, HasDerivAt (fun s => g s i j) (D i j) t)
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => metricPair (g s) (v s) (w s))
      (metricPair D (v t) (w t) + metricPair (g t) dv (w t) + metricPair (g t) (v t) dw) t := by
  have hv' (i : Index) : HasDerivAt (fun s => at4 (v s) i) (at4 dv i) t := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).hasFDerivAt.comp_hasDerivAt t hv
  have hw' (i : Index) : HasDerivAt (fun s => at4 (w s) i) (at4 dw i) t := by
    simpa only [Function.comp_def, coordinate_apply] using
      (coordinate i).hasFDerivAt.comp_hasDerivAt t hw
  have H := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset Index)) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset Index)) => ((hD i j).mul (hv' i)).mul (hw' j)))
  simpa only [metricPair, Pi.mul_apply, add_mul, Finset.sum_add_distrib] using H

/-- At a marked coordinate slice, the time derivative of a spatial column of
the inverse Jacobian is the spatial derivative of its time column. -/
theorem d4_inverseJacobian_spatial_col {Y : Four → Four} {r : Space3}
    (hY : ContDiffAt ℝ 2 Y (0,r)) (i : Axis) :
    HasDerivAt (fun t : ℝ => fderiv ℝ Y (t,r) (0,axis i))
      (fderiv ℝ (fun w : Space3 => fderiv ℝ Y (0,w) (1,0)) r (axis i)) 0 := by
  let q : Four := (0,r)
  let D := fderiv ℝ Y
  let D' := fderiv ℝ D q
  have hd : DifferentiableAt ℝ D q :=
    (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEval (v : Four) : HasFDerivAt (fun z => D z v)
      ((ContinuousLinearMap.apply ℝ Four v).comp D') q :=
    (ContinuousLinearMap.apply ℝ Four v).hasFDerivAt.comp q hd.hasFDerivAt
  have hS : fderiv ℝ (fun w : Space3 => D (0,w) (1,0)) r (axis i) =
      D' (0,axis i) (1,0) :=
    DFunLike.congr_fun ((hEval (1,0)).comp r (slice_inclusion_deriv 0 r)).fderiv (axis i)
  have hM : D' (1,0) (0,axis i) = D' (0,axis i) (1,0) :=
    hY.isSymmSndFDerivAt (by norm_num) _ _
  have hf := (hEval (0,axis i)).comp_hasDerivAt 0 (time_inclusion_deriv r 0)
  change HasDerivAt _ (fderiv ℝ (fun w : Space3 => D (0,w) (1,0)) r (axis i)) 0
  rw [hS, ← hM]
  exact hf

/-- The spatial block time jet of the pulled metric, expressed entirely in
terms of the inverse chart jets and the original metric differential. -/
theorem pullMetric_spatial_time_jet {Y : Four → Four} {g : Metric4} {r : Space3}
    (hY : ContDiffAt ℝ 2 Y (0,r))
    (hg : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) (Y (0,r))) (i j : Axis) :
    let q : Four := (0,r)
    let p := Y q
    let D := fderiv ℝ Y
    let n := D q (1,0)
    let u := D q (0,axis i)
    let v := D q (0,axis j)
    let n' := fderiv ℝ (fun w : Space3 => D (0,w) (1,0)) r
    let dg := Matrix.of (fun a b => fderiv ℝ (fun x => g x a b) p n)
    HasDerivAt (fun t : ℝ => pullMetric Y g (t,r) i.succ j.succ)
      (metricPair dg u v + metricPair (g p) (n' (axis i)) v + metricPair (g p) u (n' (axis j))) 0 := by
  intro q p D n u v n' dg
  have hY' : HasDerivAt (fun t : ℝ => Y (t,r)) n 0 :=
    (hY.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (time_inclusion_deriv r 0)
  have hg' (a b : Index) : HasDerivAt (fun t : ℝ => g (Y (t,r)) a b) (dg a b) 0 :=
    show HasDerivAt ((fun x => g x a b) ∘ fun t : ℝ => Y (t,r))
      (fderiv ℝ (fun x => g x a b) p n) 0 from
      (hg a b).hasFDerivAt.comp_hasDerivAt 0 hY'
  have he := hasDerivAt_metricPair_raw hg' (d4_inverseJacobian_spatial_col hY i)
    (d4_inverseJacobian_spatial_col hY j)
  have hpull (t : ℝ) : pullMetric Y g (t,r) i.succ j.succ =
      metricPair (g (Y (t,r))) (D (t,r) (0,axis i)) (D (t,r) (0,axis j)) := by
    rw [pullMetric_eq]
    rfl
  simpa only [hpull] using he

/-- Equality of the pulled metric on an open spatial part of the marked
coordinate slice fixes all of its tangential first derivatives there. -/
theorem tangential_metric_jet_eq_on_slice {g h : Metric4} {O : Set Space3}
    (hO : IsOpen O) (he : ∀ w ∈ O, g (0,w) = h (0,w)) {r : Space3} (hr : r ∈ O)
    (hg : ∀ a b, DifferentiableAt ℝ (fun p => g p a b) (0,r))
    (hh : ∀ a b, DifferentiableAt ℝ (fun p => h p a b) (0,r))
    (i : Axis) (a b : Index) :
    d4 (fun p => g p a b) i.succ (0,r) = d4 (fun p => h p a b) i.succ (0,r) := by
  have hEq : (fun w : Space3 => g (0,w) a b) =ᶠ[𝓝 r] (fun w : Space3 => h (0,w) a b) :=
    Filter.mem_of_superset (hO.mem_nhds hr) fun w hw => congrFun (congrFun (he w hw) a) b
  have h₁ := ((hg a b).hasFDerivAt.comp r (slice_inclusion_deriv 0 r)).fderiv
  have h₂ := ((hh a b).hasFDerivAt.comp r (slice_inclusion_deriv 0 r)).fderiv
  exact DFunLike.congr_fun (h₁.symm.trans (hEq.fderiv_eq.trans h₂)) (axis i)

/-- Differentiability of a metric component after a locally smooth pullback. -/
theorem pullMetric_differentiableAt_entry {Y : Four → Four} {g : Metric4} {p : Four}
    (hY : ContDiffAt ℝ 2 Y p)
    (hg : ∀ a b, DifferentiableAt ℝ (fun q => g q a b) (Y p)) (i j : Index) :
    DifferentiableAt ℝ (fun q => pullMetric Y g q i j) p := by
  let D := fderiv ℝ Y
  have hd : DifferentiableAt ℝ D p :=
    (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcol (a k : Index) : DifferentiableAt ℝ (fun q => at4 (D q (unit4 k)) a) p := by
    have he := ((ContinuousLinearMap.apply ℝ Four (unit4 k)).differentiableAt.comp p hd)
    simpa only [Function.comp_def, coordinate_apply, ContinuousLinearMap.apply_apply] using
      (coordinate a).differentiableAt.comp p he
  have hpull : (fun q => pullMetric Y g q i j) =
      fun q => metricPair (g (Y q)) (D q (unit4 i)) (D q (unit4 j)) := by
    funext q
    rw [pullMetric_eq]
    rfl
  rw [hpull]
  exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (((hg a b).comp p (hY.differentiableAt (by norm_num))).mul (hcol a i)).mul (hcol b j)

end QG.Scalar.Geometry
