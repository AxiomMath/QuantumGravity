import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import QG.Scalar.Geometry.Dirichlet.SpatialWord

/-! Differentiating the auxiliary translation orbit in its completed
Dirichlet norm yields physical higher spatial jets. -/

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem scalarShift_add (x y : Space3) (u : ScalarCompletion 2) :
    scalarShift (x + y) u = scalarShift x (scalarShift y u) := by
  apply scalar_ext
  intro r
  rw [scalarValue_shift, scalarValue_shift, scalarValue_shift, add_assoc]

private def slotDerivative (i : Axis) (u : ScalarCompletion 2) : ScalarCompletion 2 :=
  fderiv ℝ (fun x : Space3 => scalarShift x u) 0 (axis i)

private theorem slotDerivative_translate {u : ScalarCompletion 2}
    (h : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x u)) (i : Axis) (x : Space3) :
    scalarShift x (slotDerivative i u) =
      fderiv ℝ (fun y : Space3 => scalarShift y u) x (axis i) := by
  let F : Space3 → ScalarCompletion 2 := fun y => scalarShift y u
  have hh : Differentiable ℝ F := h.differentiable (by simp)
  have he : (fun y : Space3 => scalarShift x (F y)) = fun y => F (x + y) :=
    funext fun y => (scalarShift_add x y u).symm
  have hd := ((scalarShift x).toContinuousLinearMap.hasFDerivAt.comp (0 : Space3)
    (hh 0).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : Space3 => scalarShift x (F y)) 0 =
    (scalarShift x).toContinuousLinearMap ∘L fderiv ℝ F 0 at hd
  rw [he, show (fun y => F (x + y)) = (fun y => F (y + x)) from
    funext fun y => congrArg F (add_comm x y), fderiv_comp_add_right, zero_add] at hd
  exact congrArg (fun A : Space3 →L[ℝ] ScalarCompletion 2 => A (axis i)) hd.symm

private theorem slotDerivative_smooth_orbit {u : ScalarCompletion 2}
    (h : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x u)) (i : Axis) :
    ContDiff ℝ ∞ (fun x : Space3 => scalarShift x (slotDerivative i u)) := by
  simp_rw [slotDerivative_translate h i]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem slotDerivative_realizes {u : ScalarCompletion 2}
    (h : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x u)) (i : Axis) :
    (fun r => scalarValue r (slotDerivative i u)) = partialD (fun r => scalarValue r u) i := by
  funext r
  let A := fun x : Space3 => scalarShift x u
  have hd := ((scalarValue r).hasFDerivAt.comp 0
    ((h.differentiable (by simp)) 0).hasFDerivAt).fderiv
  change fderiv ℝ (fun x : Space3 => scalarValue r (A x)) 0 =
    (scalarValue r) ∘L fderiv ℝ A 0 at hd
  have he : (fun x : Space3 => scalarValue r (A x)) = fun x => scalarValue (x + r) u :=
    funext fun x => (scalarValue_shift x r u).trans (by rw [add_comm])
  rw [he, fderiv_comp_add_right (f := fun y => scalarValue y u), zero_add] at hd
  exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) hd.symm

private theorem scalarSpatialJets {u : ScalarCompletion 2}
    (h : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x u)) (l : List Axis) :
    ∃ v : ScalarCompletion 2, ContDiff ℝ ∞ (fun x : Space3 => scalarShift x v) ∧
      (fun r => scalarValue r v) = spatialDerivative (fun r => scalarValue r u) l := by
  induction l using List.reverseRecOn generalizing u with
  | nil => exact ⟨u, h, rfl⟩
  | append_singleton l i ih =>
    obtain ⟨v, hv, he⟩ := ih (slotDerivative_smooth_orbit h i)
    exact ⟨v, hv, he.trans (by
      rw [slotDerivative_realizes h i]
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil])⟩

/-- Every spatial derivative of each auxiliary slot belongs again to the
order-two homogeneous Dirichlet space on the actual small branch. -/
theorem StationaryEnergy.auxiliary_spatial_jets {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y) (i : AuxiliarySlot) (l : List Axis) :
    ∃ v : ScalarCompletion 2, (fun r => scalarValue r v) = spatialDerivative (auxiliarySlot (B.lift y) i) l := by
  let p := B.w (coordinates 2 y)
  let u := slot i p
  have hc (n : ℕ) : ContDiff ℝ n (fun x : Space3 => auxShift x p) := by
    have he : (fun x : Space3 => auxShift x p) = fun x => B.w (coordinates 2 (DS.translate (-x) y)) :=
      funext fun x => (B.graph_translate hy x).symm
    rw [he]
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hx : coordinates 2 (DS.translate (-x) y) ∈ Metric.ball 0 B.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      refine (coordinates_norm_le_xNorm (X_translate hy.1 (-x))).trans_lt ?_
      simpa only [xNorm_translate] using hy.2
    exact (B.graph_analytic _ hx).contDiffAt.comp x (contDiff_coordinates_translate_neg hs 2 n).contDiffAt
  have h : ContDiff ℝ ∞ (fun x : Space3 => scalarShift x u) := by
    rw [contDiff_infty]
    intro n
    have he : (fun x : Space3 => scalarShift x u) = (slot i) ∘ (fun x => auxShift x p) :=
      funext fun x => (slot_shift x i p).symm
    rw [he]
    exact (slot i).contDiff.comp (hc n)
  obtain ⟨v, _, hv⟩ := scalarSpatialJets h l
  refine ⟨v, ?_⟩
  rw [hv]
  congr 1
  funext r
  exact (congrFun (auxiliarySlot_realizeAux p i) r).symm

end QG.Scalar.Geometry.Dirichlet
