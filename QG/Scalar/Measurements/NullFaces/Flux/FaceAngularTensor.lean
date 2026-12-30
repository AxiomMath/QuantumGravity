import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularDecay

/-! Two sphere divergences recover the shear integral as a scalar
coefficient of one smooth field, uniformly in the harmonic degree. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℝ} {f : ℝ × Space3 → ℝ}

open Matrix QG.Scalar.Barriers
open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open scoped Matrix

private theorem angular_screen_fixed (n : Angle) (B : Mat3) :
    TTproject n.val (TTproject n.val B) = TTproject n.val B := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  change Project n.val * TTproject n.val B * Project n.val -
    ((Project n.val * TTproject n.val B).trace / 2) • Project n.val = _
  rw [project_mul_ttproject _ hn, ttproject_mul_project _ hn,
    ttproject_trace _ hn, zero_div, zero_smul, sub_zero]

private theorem angular_screen_dot (n : Angle) (A B : Mat3) :
    dot3 (TTproject n.val B) (TTproject n.val A) = dot3 B (TTproject n.val A) := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  let P := Project n.val
  let T := TTproject n.val A
  have hL : P * T = T := project_mul_ttproject _ hn _
  have hR : T * P = T := ttproject_mul_project _ hn _
  have hTr : T.trace = 0 := ttproject_trace _ hn _
  have hP : Pᵀ = P := project_transpose _ hn
  change dot3 (P * B * P - ((P * B).trace/2) • P) T = dot3 B T
  rw [dot3_eq_trace,dot3_eq_trace,transpose_sub,transpose_mul,transpose_mul,transpose_smul,
    hP,sub_mul,smul_mul,hL,trace_sub,trace_smul,hTr,smul_zero,sub_zero,
    Matrix.mul_assoc P (Bᵀ * P),Matrix.mul_assoc Bᵀ,hL]
  rw [← Matrix.mul_assoc,trace_mul_cycle,hR,trace_mul_comm]

private theorem angular_screen_smooth {A : ℝ × Space3 → Mat3}
    (h : ∀ i j, FaceAngularSmooth d (fun p => A p i j)) (i j : Axis) :
    FaceAngularSmooth d (fun p => TTproject p.2 (A p) i j) := by
  intro r hr n m
  have hN : n.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  have hP (i j : Axis) : ContDiffAt ℝ m (fun p : ℝ × Space3 => Project p.2 i j) (r,n.val) :=
    contDiffAt_const.sub (((FaceAngularSmooth.coord d i r hr n m).mul
      (FaceAngularSmooth.coord d j r hr n m)).div
        (((contDiffAt_norm ℝ hN).comp (r,n.val) contDiffAt_snd).pow 2)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hN)))
  have hPA (i j : Axis) : ContDiffAt ℝ m (fun p => (Project p.2 * A p) i j) (r,n.val) := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun l _ => (hP i l).mul (h l j r hr n m)
  have hPAP : ContDiffAt ℝ m (fun p => (Project p.2 * A p * Project p.2) i j) (r,n.val) := by
    change ContDiffAt ℝ m (fun p => ∑ l, (Project p.2 * A p) i l * Project p.2 l j) _
    exact ContDiffAt.sum fun l _ => (hPA i l).mul (hP l j)
  simp only [TTproject,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag]
  exact hPAP.sub (((ContDiffAt.sum fun l _ => hPA l l).div_const 2).mul (hP i j))

theorem faceAngular_shear {A : ℝ × Space3 → Mat3}
    (h : ∀ i j, FaceAngularSmooth d (fun p => A p i j)) :
    ∃ g, FaceAngularSmooth d g ∧ ∀ (H : Harmonics) (j : ModeIndex) (r : ℝ), r ∈ Icc 0 d →
      faceAngularCoefficient H g j r =
        ∫ n : Angle, dot3 (A (r,n.val)) (sphereHess (H.atMode j) n.val) ∂solid := by
  let B (p : ℝ × Space3) := TTproject p.2 (A p)
  have hB (i j) : FaceAngularSmooth d (fun p => B p i j) := angular_screen_smooth h i j
  let v (j : Axis) (p : ℝ × Space3) := flatFaceSphereTensorDiv (fun n => B (p.1,n)) j p.2
  have hv (j) : FaceAngularSmooth d (v j) :=
    faceAngular_div (V := fun i p => B p i j) (fun i => hB i j)
  refine ⟨_,faceAngular_div hv,?_⟩
  intro H j r hr
  obtain ⟨U,hU,hS,hf⟩ := faceAngular_neighbourhood
    (v := fun i : Axis × Axis => fun n => B (r,n) i.1 i.2) 2
    (fun i n => (hB i.1 i.2 r hr n 2).comp (f := fun y : Space3 => (r,y))
      n.val (contDiffAt_const.prodMk contDiffAt_id))
  refine (flatFaceSphereTensorDiv_trace_adjoint (B := fun n => B (r,n)) hU hS H j
    (fun i l => hf (i,l)) (fun n => angular_screen_fixed n _)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun n => angular_screen_dot n _ _)

end QG.Scalar.Measurements.Stations
