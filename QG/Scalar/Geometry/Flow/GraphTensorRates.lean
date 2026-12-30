import QG.Scalar.Geometry.Dirichlet.FieldPath
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy

/-! Evaluation of the strong stationary graph derivative in the
pointwise metric and momentum tensors. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private def conformalEvaluation (x : Space3) : Auxiliary 2 →L[ℝ] ℝ :=
  scalarValue x ∘L slot (false,none)

private def spatialAuxiliaryEvaluation (x : Space3) (i j : Axis) :
    Auxiliary 2 →L[ℝ] ℝ :=
  BoundedContinuousFunction.evalCLM ℝ x ∘L
    scalarDerivativeBCF [j] (by simp) ∘L slot (false,some i)

private theorem spatialAuxiliaryEvaluation_apply (x : Space3) (i j : Axis) (p : Auxiliary 2) :
    spatialAuxiliaryEvaluation x i j p = partialD ((realizeAux p).1.2 i) j x := by
  have he : (realizeAux p).1.2 i = ⇑(scalarDerivativeBCF [] (by simp) (slot (false,some i) p)) := rfl
  rw [he, scalarDerivativeBCF_partialD]
  rfl

private def longitudinalEvaluation (x : Space3) (i j : Axis) : Auxiliary 2 →L[ℝ] ℝ :=
  spatialAuxiliaryEvaluation x i j + spatialAuxiliaryEvaluation x j i -
    (2 / 3 * kr i j) • ∑ k : Axis, spatialAuxiliaryEvaluation x k k

private theorem longitudinalEvaluation_apply (x : Space3) (i j : Axis) (p : Auxiliary 2) :
    longitudinalEvaluation x i j p = longitudinal (realizeAux p).1.2 i j x := by
  simp only [longitudinalEvaluation, sub_apply, add_apply, smul_apply, smul_eq_mul,
    _root_.sum_apply, spatialAuxiliaryEvaluation_apply, longitudinal, divergence]
  ring

/-- The potential part of the graph speed has its physical trace and
longitudinal derivative in the full tensor time derivatives. -/
theorem PhaseGradient.solves_tensor_graph_velocity {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {r T : ℝ} {y : Amp} {f : ℝ → Amp}
    (hG : r ≤ G.radius) (hf : solves r G.grad y f T) {t : ℝ} (ht : t ∈ Ioo (-T) T)
    {u : Potential 2}
    (hu : (fderiv ℝ B.w (coordinates 2 (f t))
      (coordinates 2 (vectorField (G.grad (f t))))).1 = u) :
    ∀ (x : Space3) (i j : Axis),
      HasDerivAt (fun s => spatialMetric c (f s) (B.lift (f s)) x i j)
        (kr i j * scalarValue x u.1 + c.kappa * velocity (G.grad (f t)) (tt i j) x) t ∧
      HasDerivAt (fun s => spatialMomentum c (f s) (B.lift (f s)) x i j)
        (c.kappa⁻¹ * velocity (vectorField (G.grad (f t))) (tt i j) x +
          longitudinal (fun k w => scalarValue w (vectorComponent k u.2)) i j x) t := by
  intro x i j
  let a := fun s => B.w (coordinates 2 (f s))
  let W := fderiv ℝ B.w (coordinates 2 (f t)) (coordinates 2 (vectorField (G.grad (f t))))
  have hball := (hf.2 t (Ioo_subset_Icc_self ht)).1
  have hz : coordinates 2 (f t) ∈ Metric.ball 0 B.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hball.1).trans_lt (hball.2.trans_le (hG.trans G.subset))
  have hd : HasDerivAt a W t := (B.graph_analytic _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (solves_coordinates_hasDerivAt hf 2 t (Ioo_subset_Icc_self ht))
  have hcv : conformalEvaluation x W = scalarValue x u.1 := by
    change scalarValue x W.1.1 = _
    rw [show W.1 = u from hu]
  have hp := ((conformalEvaluation x).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [hcv] at hp
  have hq := solves_position_deriv hf ht (tt i j) x
  have hp' := (hp.mul_const (kr i j)).add (hq.const_mul c.kappa)
  have hY := (longitudinalEvaluation x i j).hasFDerivAt.comp_hasDerivAt t hd
  have hYv : longitudinalEvaluation x i j W =
      longitudinal (fun k w => scalarValue w (vectorComponent k u.2)) i j x := by
    rw [longitudinalEvaluation_apply]
    have he : (realizeAux W).1.2 = (fun k w => scalarValue w (vectorComponent k u.2)) := by
      funext k w
      change scalarValue w (vectorComponent k W.1.2) = _
      rw [show W.1 = u from hu]
    rw [he]
  rw [hYv] at hY
  have hP := ((solves_velocity_deriv hf ht (tt i j) x).div_const c.kappa).add hY
  constructor
  · rw [mul_comm (scalarValue x u.1) (kr i j)] at hp'
    apply hp'.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => rfl
  · rw [div_eq_mul_inv, mul_comm _ c.kappa⁻¹] at hP
    apply hP.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro s
    change spatialMomentum c (f s) (B.lift (f s)) x i j =
      velocity (f s) (tt i j) x / c.kappa + longitudinalEvaluation x i j (a s)
    rw [longitudinalEvaluation_apply]
    simp only [a, spatialMomentum, StationaryEnergy.lift, Matrix.of_apply, longitudinal, divergence]
    ring

end QG.Scalar.Geometry.Dirichlet
