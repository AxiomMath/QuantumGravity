import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficient

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

theorem FlightFrameCoefficient.diff (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    (i : Axis) : FlightFrameCoefficient I (fun t => partialD (f t) i) := by
  obtain ⟨u, hu, he⟩ := hf
  have hOpen : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  let v (p : E × Space3) := fderiv ℝ u p (0, axis i)
  refine ⟨v, (hu.fderiv_of_isOpen hOpen (m := ∞) (by simp)).clm_apply contDiffOn_const, ?_⟩
  intro t ht x r
  let T (y : Space3) := (t, y)
  let L : Space3 →L[ℝ] E × Space3 :=
    (0 : Space3 →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Space3)
  have hT : HasFDerivAt T L x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hAt : ContDiffAt ℝ ∞ u (t, x) :=
    hu.contDiffAt (hOpen.mem_nhds ⟨ht, mem_univ x⟩)
  have hDer := (hAt.differentiableAt (by simp)).hasFDerivAt
  have hEval := ((scalarValue r).hasFDerivAt.comp x (hDer.comp x hT)).fderiv
  change fderiv ℝ (fun y : Space3 => scalarValue r (u (t, y))) x =
    (scalarValue r).comp ((fderiv ℝ u (t, x)).comp L) at hEval
  have hEq : (fun y : Space3 => scalarValue r (u (t, y))) = fun y => f t (y + r) :=
    funext fun y => (he t ht y r).trans (by rw [add_comm])
  rw [hEq, fderiv_comp_add_right, add_comm x r] at hEval
  exact (congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i)) hEval).symm

theorem FlightFrameCoefficient.word (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    (l : List Axis) : FlightFrameCoefficient I (fun t => spatialDerivative (f t) l) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.diff hI i

end QG.Scalar.Fields
