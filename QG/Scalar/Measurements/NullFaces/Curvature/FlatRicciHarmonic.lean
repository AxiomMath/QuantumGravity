import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie

/-! The two angular adjoints for the trace-free metric block. -/

noncomputable section

open Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open QG.Geometry (partialD_comm)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceSpherePartial_mul flatFaceSphereDiv_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private flatFaceSpherePartial_coordinate from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Column divergence of the Cartesian representation of the angular block. -/
def flatFaceSphereTensorDiv (B : Space3 → Mat3) (j : Axis) : Function3 :=
  flatFaceSphereDiv (fun i n => B n i j)

private theorem flatFaceSphereDiv_smoothOn {U : Set Space3} (hU : IsOpen U)
    {k : ℕ} {v : Vector3} (hv : ∀ i, ContDiffOn ℝ (k+1 : ℕ) (v i) U) :
    ContDiffOn ℝ k (flatFaceSphereDiv v) U := by
  refine (ContDiffOn.sum fun i _ => flatFaceSpherePartial_smoothOn hU (m := k) (hv i) i).sub ?_
  exact contDiffOn_const.mul (ContDiffOn.sum fun i _ =>
    (coordinate_smooth i k).contDiffOn.mul ((hv i).of_le (by norm_cast; omega)))

private theorem flatFaceSphere_harmonicHess_pair
    {f : Function3} (hf : ContDiff ℝ 2 f) {n : Space3} (hn : ‖n‖ = 1)
    (B : Mat3) (hB : TTproject n B = B) :
    let g (j : Axis) (x : Space3) :=
      partialD f j x - x j * ∑ k : Axis, x k * partialD f k x
    (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (g j) i n) =
      dot3 B (sphereHess f n) := by
  intro g
  let P := Project n
  let A := cartesianHessian f n
  let v : Axis → ℝ := fun i => n i
  let S (x : Space3) := ∑ k : Axis, x k * partialD f k x
  let w (i : Axis) := flatFaceSpherePartial S i n
  have hPB : P * B = B := by rw [← hB]; exact project_mul_ttproject n hn B
  have hBP : B * P = B := by rw [← hB]; exact ttproject_mul_project n hn B
  have hBv : B *ᵥ v = 0 := by rw [← hB]; exact ttproject_mul_normal n hn B
  have hTr : B.trace = 0 := by rw [← hB]; exact ttproject_trace n hn B
  have hBT : Bᵀ * P = Bᵀ := by
    rw [← show Pᵀ = P from project_transpose n hn, ← transpose_mul,hPB]
  have hPartial (j : Axis) : ContDiff ℝ 1 (partialD f j) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcoord (j : Axis) : DifferentiableAt ℝ (fun y : Space3 => y j) n :=
    (coordinate_smooth j 1).differentiable one_ne_zero n
  have hg (j : Axis) := (hPartial j).differentiable one_ne_zero n
  have hS : DifferentiableAt ℝ S n :=
    DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hcoord j).mul (hg j)
  have hGrad (i j : Axis) :
      flatFaceSpherePartial (g j) i n = (P * A) i j - S n * P i j - w i * v j := by
    have hPA : flatFaceSpherePartial (partialD f j) i n = (P * A) i j := by
      rw [flatFaceSpherePartial_eq_gradient _ _ hn]
      change (∑ k : Axis, P i k * partialD (partialD f j) k n) = _
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by
        change P i k * partialD (partialD f j) k n = P i k * partialD (partialD f k) j n
        rw [partialD_comm hf j k]
    have hCoord : flatFaceSpherePartial (fun x : Space3 => x j) i n = P i j := by
      rw [flatFaceSpherePartial_coordinate]
      simp only [P,Project,Matrix.of_apply,hn,one_pow,div_one]
      rw [show kr j i = kr i j by simp [kr,eq_comm]]
    have hDiff :
        flatFaceSpherePartial (g j) i n = flatFaceSpherePartial (partialD f j) i n -
          flatFaceSpherePartial (fun x : Space3 => x j * S x) i n := by
      rw [flatFaceSpherePartial_apply_screen,flatFaceSpherePartial_apply_screen,
        flatFaceSpherePartial_apply_screen]
      change (fderiv ℝ (fun x => partialD f j x - x j * S x) n) _ = _
      have hM : DifferentiableAt ℝ (fun x : Space3 => x j * S x) n := (hcoord j).fun_mul hS
      rw [fderiv_fun_sub (hg j) hM,_root_.sub_apply]
    rw [hDiff,hPA,flatFaceSpherePartial_mul (hcoord j) hS,hCoord]
    dsimp only [v,w]
    ring
  have hOuter : (Bᵀ * vecMulVec w v).trace = 0 := by
    rw [Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, transpose_transpose, hBv, zero_dotProduct]
  have hBT' : P * Bᵀ = Bᵀ := by
    rw [← show Pᵀ = P from project_transpose n hn, ← transpose_mul,hBP]
  have hTT : dot3 B (TTproject n A) = dot3 B A := by
    change dot3 B (P * A * P - ((P * A).trace / 2) • P) = _
    simp only [dot3_eq_trace,Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul]
    rw [← Matrix.mul_assoc Bᵀ (P * A) P, ← Matrix.mul_assoc Bᵀ P A, hBT,
      trace_mul_comm (Bᵀ * A) P, ← Matrix.mul_assoc P Bᵀ A, hBT', trace_transpose, hTr]
    ring
  have hEntries :
      (Matrix.of fun i j => flatFaceSpherePartial (g j) i n) =
        P * A - S n • P - vecMulVec w v := by
    ext i j
    simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,hGrad]
  change dot3 B (Matrix.of fun i j => flatFaceSpherePartial (g j) i n) = dot3 B (TTproject n A)
  rw [hEntries,hTT]
  rw [dot3_eq_trace, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_sub,
    trace_smul, smul_eq_mul, hBT, trace_transpose, hTr, mul_zero, sub_zero, hOuter, sub_zero,
    ← Matrix.mul_assoc, hBT, ← dot3_eq_trace]

/-- The mixed projection of angular tensor divergence gives the negative
trace-free harmonic read. -/
theorem flatFaceSphereTensorDiv_gradient_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) {B : Space3 → Mat3}
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun n => B n i j) U)
    (hTF : ∀ n : Angle, TTproject n.val (B n.val) = B n.val) :
    (∫ n : Angle, ∑ j : Axis, flatFaceSphereTensorDiv B j n.val *
        sphereGradient (H.atMode m) n.val j ∂solid) =
      -(∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode m) n.val) ∂solid) := by
  let f := H.atMode m
  let g (j : Axis) (n : Space3) := flatFaceSpherePartial f j n
  let D (j : Axis) := flatFaceSphereTensorDiv B j
  let F (j : Axis) (n : Space3) := ∑ i : Axis, B n i j * flatFaceSpherePartial (g j) i n
  have hg (j : Axis) : ContDiffOn ℝ 1 (g j) U :=
    flatFaceSpherePartial_smoothOn hU (m := 1) (H.smooth m.degree m.component 2).contDiffOn j
  have hD (j : Axis) : ContDiffOn ℝ 0 (D j) U :=
    flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => hB i j)
  have hI (j : Axis) : Integrable (fun n : Angle => D j n.val * g j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((hD j).mul ((hg j).of_le (by decide)) |>.contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt
  have hF (j : Axis) : Integrable (fun n : Angle => F j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
        ((hB i j).of_le (by decide : (0 : ℕ∞ω) ≤ 1)).mul
          (flatFaceSpherePartial_smoothOn hU (m := 0) (hg j) i))).contDiffAt
          (hU.mem_nhds (hSphere n.property)) |>.continuousAt
  have hAdj (j : Axis) : (∫ n : Angle, D j n.val * g j n.val ∂solid) =
      -(∫ n : Angle, F j n.val ∂solid) :=
    flatFaceSphereDiv_adjoint hU hSphere (fun i => hB i j) (hg j)
  have he (n : Angle) : (∑ j : Axis, F j n.val) =
      dot3 (B n.val) (sphereHess f n.val) := by
    simp only [F]
    rw [Finset.sum_comm]
    exact flatFaceSphere_harmonicHess_pair (H.smooth m.degree m.component 2)
      (mem_sphere_zero_iff_norm.mp n.property) (B n.val) (hTF n)
  have hgval (n : Angle) (j : Axis) : g j n.val = sphereGradient f n.val j :=
    flatFaceSpherePartial_eq_gradient _ _ (mem_sphere_zero_iff_norm.mp n.property)
  rw [← integral_congr_ae (.of_forall he)]
  calc
    _ = ∫ n : Angle, ∑ j : Axis, D j n.val * g j n.val ∂solid :=
      integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun j _ => by rw [hgval])
    _ = -∫ n : Angle, ∑ j : Axis, F j n.val ∂solid := by
      rw [integral_finsetSum _ (fun j _ => hI j), integral_finsetSum _ (fun j _ => hF j)]
      simp only [hAdj, Finset.sum_neg_distrib]

/-- Twice integrating the angular divergence transfers both derivatives
onto the scalar harmonic in the angular trace equation. -/
theorem flatFaceSphereTensorDiv_trace_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) {B : Space3 → Mat3}
    (hB : ∀ i j, ContDiffOn ℝ 2 (fun n => B n i j) U)
    (hTF : ∀ n : Angle, TTproject n.val (B n.val) = B n.val) :
    readScalar H m (flatFaceSphereDiv (flatFaceSphereTensorDiv B)) =
      ∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode m) n.val) ∂solid := by
  have h := flatFaceSphereDiv_adjoint hU hSphere
    (v := flatFaceSphereTensorDiv B)
    (fun j => flatFaceSphereDiv_smoothOn hU (k := 1) (fun i => hB i j))
    (H.smooth m.degree m.component 1).contDiffOn
  refine h.trans ?_
  rw [neg_eq_iff_eq_neg]
  exact (integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun i _ =>
    congrArg (flatFaceSphereTensorDiv B i n.val * ·)
      (flatFaceSpherePartial_eq_gradient _ i (mem_sphere_zero_iff_norm.mp n.property)))).trans
    (flatFaceSphereTensorDiv_gradient_adjoint hU hSphere H m
      (fun i j => (hB i j).of_le (by decide)) hTF)

/-- The scalar Laplacian term in the angular trace projects to the negative
harmonic eigenvalue in the original solid-angle normalization. -/
theorem flatFaceSphereLaplacian_read {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) (hm : 2 ≤ m.degree)
    {f : Function3} (hf : ContDiffOn ℝ 2 f U) :
    readScalar H m (flatFaceSphereDiv (fun i => flatFaceSpherePartial f i)) =
      -(angular m * readScalar H m f) := by
  have h := flatFaceSphereDiv_adjoint hU hSphere
    (v := fun i => flatFaceSpherePartial f i)
    (fun i => flatFaceSpherePartial_smoothOn hU (m := 1) hf i)
    (H.smooth m.degree m.component 1).contDiffOn
  refine h.trans (congrArg Neg.neg ?_)
  refine (integral_congr_ae (.of_forall fun n => Finset.sum_congr rfl fun i _ => ?_)).trans
    (flatFaceSphereGradient_read hU hSphere H m hm (hf.of_le (by decide)))
  exact congrArg (flatFaceSpherePartial f i n.val * ·)
    (flatFaceSpherePartial_eq_gradient (H.atMode m) i (mem_sphere_zero_iff_norm.mp n.property))

end QG.Scalar.Laboratory
