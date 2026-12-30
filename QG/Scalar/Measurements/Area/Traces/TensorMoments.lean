import QG.Scalar.Measurements.Area.Traces.AngularNormalization
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane

/-! Angular integration by parts for the optical plane symbol. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open scoped ContDiff Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory

open private flatFaceSphereDiv_adjoint_global flatFaceSpherePartial_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private project_as_rank_one project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private theorem dot3_sphereHess_of_screen (Y : Function3) {n : Space3} (hn : ‖n‖ = 1)
    {T : Mat3} (hSym : Tᵀ = T) (hTr : T.trace = 0) (hN : n.ofLp ᵥ* T = 0) :
    dot3 T (sphereHess Y n) = dot3 T (cartesianHessian Y n) := by
  let A := cartesianHessian Y n
  have hPS : Project n * T = T := by
    rw [project_as_rank_one n hn, sub_mul, one_mul, vecMulVec_mul, hN, vecMulVec_zero, sub_zero]
  have hSP : T * Project n = T := by
    simpa only [transpose_mul, hSym, project_transpose n hn] using congrArg Matrix.transpose hPS
  change dot3 T (Project n * A * Project n - ((Project n * A).trace/2) • Project n) = dot3 T A
  rw [dot3_eq_trace, dot3_eq_trace, hSym, mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    ← Matrix.mul_assoc T (Project n * A) (Project n), ← Matrix.mul_assoc T (Project n) A, hSP,
    Matrix.trace_mul_comm (T * A) (Project n), ← Matrix.mul_assoc, hPS, hTr, smul_zero, sub_zero]

/-- Twice transferring the angular derivative of a smooth function to the
    columns of a symmetric trace-free tangential matrix. -/
theorem tensorHessian_solid_adjoint {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {T : Space3 → Mat3} (hT : ∀ i j, ContDiff ℝ 1 (fun x => T x i j))
    {W : Vector3} (hW : ∀ j, ContDiff ℝ 1 (W j))
    (hSym : ∀ n : Angle, (T n.val)ᵀ = T n.val)
    (hTr : ∀ n : Angle, (T n.val).trace = 0)
    (hTn : ∀ n : Angle, n.val.ofLp ᵥ* T n.val = 0)
    (hWn : ∀ n : Angle, ∑ i : Axis, n.val i * W i n.val = 0)
    (hDiv : ∀ (n : Angle) (j : Axis),
      flatFaceSphereDiv (fun i x => T x i j) n.val = W j n.val) :
    (∫ n : Angle, dot3 (T n.val) (sphereHess Y n.val) ∂solid) =
      ∫ n : Angle, flatFaceSphereDiv W n.val * Y n.val ∂solid := by
  let G (j : Axis) := partialD Y j
  have hG (j : Axis) : ContDiff ℝ 1 (G j) := partialD_smooth hY j
  have hCols (n : Angle) (j : Axis) : (∑ i : Axis, T n.val i j * n.val i) = 0 := by
    have h := congrFun (hTn n) j
    change (∑ i : Axis, n.val i * T n.val i j) = 0 at h
    simpa only [mul_comm] using h
  have hFirst (n : Angle) : dot3 (T n.val) (sphereHess Y n.val) =
      ∑ j : Axis, ∑ i : Axis, T n.val i j * flatFaceSpherePartial (G j) i n.val := by
    rw [dot3_sphereHess_of_screen Y (mem_sphere_zero_iff_norm.mp n.property) (hSym n)
      (hTr n) (hTn n)]
    unfold dot3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
      hCols, zero_mul, sub_zero]
    exact Finset.sum_congr rfl fun i _ => by
      have hSwap : partialD (partialD Y i) j n.val = partialD (partialD Y j) i n.val :=
        congrArg (fun A : Mat3 => A j i) (cartesianHessian_symm hY n.val)
      change T n.val i j * partialD (partialD Y i) j n.val =
        T n.val i j * partialD (partialD Y j) i n.val
      rw [hSwap]
  have hSecond (n : Angle) : (∑ j : Axis, W j n.val * flatFaceSpherePartial Y j n.val) =
      ∑ j : Axis, W j n.val * G j n.val := by
    unfold flatFaceSpherePartial
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (W _ _), ← Finset.sum_mul,
      hWn, zero_mul, sub_zero, G]
  have hI (j : Axis) :
      Integrable (fun n : Angle => ∑ i : Axis, T n.val i j * flatFaceSpherePartial (G j) i n.val) solid :=
    solid_continuous_integrable (continuous_finsetSum _ fun i _ => (hT i j).continuous.mul
      ((flatFaceSpherePartial_smooth (m := 0) (hG j) i).continuous))
  have hJ (j : Axis) : Integrable (fun n : Angle => W j n.val * G j n.val) solid :=
    solid_continuous_integrable ((hW j).continuous.mul (hG j).continuous)
  have hAdj (j : Axis) : (∫ n : Angle, ∑ i : Axis, T n.val i j * flatFaceSpherePartial (G j) i n.val ∂solid) =
      -(∫ n : Angle, W j n.val * G j n.val ∂solid) := by
    have h := flatFaceSphereDiv_adjoint_global (fun i => hT i j) (hG j)
    simp_rw [hDiv] at h
    rw [h, neg_neg]
  rw [integral_congr_ae (ae_of_all _ hFirst), integral_finsetSum _ (fun j _ => hI j)]
  simp_rw [hAdj]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hJ j)]
  rw [flatFaceSphereDiv_adjoint_global hW (hY.of_le (by decide)), integral_congr_ae (ae_of_all _ hSecond)]

end QG.Scalar.Measurements.Area.Cone
