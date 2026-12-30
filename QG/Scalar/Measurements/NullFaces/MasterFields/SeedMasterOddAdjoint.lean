import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngularSource
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! The odd projection of the symmetrized angular derivative. -/

noncomputable section

open Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open QG.Geometry (partialD_mul partialD_sum)
open scoped ContDiff Matrix

namespace QG.Scalar.Laboratory

open private crossMatrix_mul_normal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private coordinate_partial from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private flatFaceSpherePartial_smoothOn from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false

private def seedMasterRotateCovector (v : Vector3) (i : Axis) (n : Space3) : ℝ :=
  ∑ j : Axis, crossMatrix n i j * v j n

private theorem seedMaster_crossMatrix_partial (n : Space3) (i j k : Axis) :
    partialD (fun x => crossMatrix x j k) i n = crossMatrix (axis i) j k := by
  have hNeg (f : Function3) : partialD (fun x => -f x) i n = -partialD f i n := by
    simp only [partialD, fderiv_fun_neg, _root_.neg_apply]
  have hZero : partialD (fun _ : Space3 => 0) i n = 0 := by simp [partialD]
  fin_cases j <;> fin_cases k <;>
    simp [crossMatrix, axis, PiLp.single_apply, hNeg, hZero, coordinate_partial, eq_comm]

private theorem seedMaster_symmGradient_pair_of_tangent (v : Vector3) (n : Space3)
    (B : Mat3) (hSym : Bᵀ = B) (hNormal : B *ᵥ (fun i => n i) = 0) :
    dot3 (seedMasterSymmGradient v n) B =
      2 * ∑ i : Axis, ∑ j : Axis, B i j * partialD (v j) i n := by
  have hEntry (i j : Axis) : B j i = B i j := congrArg (fun A : Mat3 => A i j) hSym
  have hCol (j : Axis) : (∑ i : Axis, B i j * n i) = 0 := by
    have h : (∑ i : Axis, B j i * n i) = 0 := congrFun hNormal j
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [hEntry i j]
  have hReduce :
      (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (v j) i n) =
        ∑ i : Axis, ∑ j : Axis, B i j * partialD (v j) i n := by
    rw [Finset.sum_comm (f := fun i j => B i j * flatFaceSpherePartial (v j) i n),
      Finset.sum_comm (f := fun i j => B i j * partialD (v j) i n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul, hCol, zero_mul, sub_zero]
  simp only [dot3, seedMasterSymmGradient, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => flatFaceSpherePartial (v i) j n * B i j)]
  simp only [hEntry, mul_comm (flatFaceSpherePartial _ _ _), hReduce, two_mul]

private theorem seedMaster_rotateCovector_pair (v : Vector3) {n : Space3}
    (hv : ∀ i, DifferentiableAt ℝ (v i) n) (B : Mat3) (hSym : Bᵀ = B) :
    (∑ i : Axis, ∑ j : Axis, B i j * partialD (seedMasterRotateCovector v j) i n) =
      ∑ i : Axis, ∑ j : Axis, (B * crossMatrix n) i j * partialD (v j) i n := by
  have hDeriv (i j : Axis) : partialD (seedMasterRotateCovector v j) i n =
      (∑ k : Axis, crossMatrix (axis i) j k * v k n) +
        ∑ k : Axis, crossMatrix n j k * partialD (v k) i n := by
    have hC (k : Axis) : DifferentiableAt ℝ (fun x => crossMatrix x j k) n :=
      (crossMatrix_smooth j k).contDiffAt.differentiableAt (by decide)
    unfold seedMasterRotateCovector
    rw [partialD_sum Finset.univ (f := fun k x => crossMatrix x j k * v k x)
      (fun k _ => (hC k).mul (hv k))]
    simp only [partialD_mul (hC _) (hv _), seedMaster_crossMatrix_partial, Finset.sum_add_distrib]
    rw [add_comm]
    simp only [mul_comm (v _ n)]
  have hSkew :
      (∑ i : Axis, ∑ j : Axis, B i j * ∑ k : Axis, crossMatrix (axis i) j k * v k n) = 0 := by
    have h10 : B 1 0 = B 0 1 := congrArg (fun A : Mat3 => A 0 1) hSym
    have h20 : B 2 0 = B 0 2 := congrArg (fun A : Mat3 => A 0 2) hSym
    have h21 : B 2 1 = B 1 2 := congrArg (fun A : Mat3 => A 1 2) hSym
    norm_num [Fin.sum_univ_three, crossMatrix, axis, PiLp.single_apply, h10,h20,h21]
    ring
  simp only [hDeriv, mul_add, Finset.sum_add_distrib, hSkew, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem seedMaster_odd_pair_pointwise {Y : Function3} (hY : ContDiff ℝ 2 Y)
    (v : Vector3) {n : Space3} (hn : ‖n‖ = 1) (hv : ∀ i, DifferentiableAt ℝ (v i) n) :
    dot3 (seedMasterSymmGradient v n) (oddHarmonic Y n) =
      2 * dot3 (seedMasterSymmGradient (seedMasterRotateCovector v) n) (sphereHess Y n) := by
  let T := sphereHess Y n
  let C := crossMatrix n
  let B := oddHarmonic Y n
  have hT : Tᵀ = T := ttproject_transpose n hn _ (cartesianHessian_symm hY n)
  have hCT : (C * T)ᵀ = C * T := crossMatrix_ttproject_symm n hn _ (cartesianHessian_symm hY n)
  have hFlip : -(C * T) = T * C := by
    rw [← hCT, transpose_mul, hT, crossMatrix_transpose, Matrix.mul_neg, neg_neg]
  have hB : B = (2 : ℝ) • (T * C) := by
    change -C * T + (-C * T)ᵀ = _
    rw [neg_mul, transpose_neg, hCT, hFlip, two_smul]
  have hSym : Bᵀ = B := by simp [B, oddHarmonic, transpose_add, add_comm]
  have hnT : T *ᵥ (fun i => n i) = 0 := ttproject_mul_normal n hn _
  have hnB : B *ᵥ (fun i => n i) = 0 := by
    rw [hB, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, crossMatrix_mul_normal, Matrix.mulVec_zero,
      smul_zero]
  change dot3 (seedMasterSymmGradient v n) B = 2 * dot3 _ T
  rw [seedMaster_symmGradient_pair_of_tangent v n B hSym hnB,
    seedMaster_symmGradient_pair_of_tangent _ n T hT hnT, seedMaster_rotateCovector_pair v hv T hT, hB]
  simp only [C, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private theorem seedMaster_rotateCovector_gradient_pair (Y : Function3) (v : Vector3) (n : Space3) :
    (∑ j : Axis, sphereGradient Y n j * seedMasterRotateCovector v j n) =
      ∑ i : Axis, v i n * oddCurl Y n i := by
  have hSkew (i j : Axis) : crossMatrix n j i = -crossMatrix n i j :=
    congrArg (fun A : Mat3 => A i j) (crossMatrix_transpose n)
  change (∑ j : Axis, sphereGradient Y n j * ∑ i : Axis, crossMatrix n j i * v i n) =
    ∑ i : Axis, v i n * ∑ j : Axis, -(crossMatrix n i j) * sphereGradient Y n j
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hSkew i j]
  ring

/-- The odd tensor projection of the symmetrized angular derivative is
twice the shifted angular eigenvalue times the odd curl read. -/
theorem seedMasterSymmGradient_odd_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    (hj : 2 ≤ j.degree) {v : Vector3} (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) :
    (∫ n : Angle, dot3 (seedMasterSymmGradient v n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) =
      2 * (angular j - 2) *
        ∫ n : Angle, ∑ i : Axis, v i n.val * oddCurl (H.atMode j) n.val i ∂solid := by
  have hw (i : Axis) : ContDiffOn ℝ 1 (seedMasterRotateCovector v i) U :=
    ContDiffOn.sum fun k _ => ((crossMatrix_smooth i k).of_le
      (by decide : (1 : ℕ∞ω) ≤ 3)).contDiffOn.mul (hv k)
  have hPoint (n : Angle) := seedMaster_odd_pair_pointwise (Y := H.atMode j)
    (H.smooth j.degree j.component 2) v
    (mem_sphere_zero_iff_norm.mp n.property)
    (fun i => ((hv i).contDiffAt (hU.mem_nhds (hSphere n.property))).differentiableAt_one)
  have h := flatFaceSphereHess_symmGradient_adjoint hU hSphere H j hj hw
  change (∫ n : Angle, dot3 (seedMasterSymmGradient (seedMasterRotateCovector v) n.val)
      (sphereHess (H.atMode j) n.val) ∂solid) = _ at h
  rw [integral_congr_ae (.of_forall hPoint), integral_const_mul, h]
  simp_rw [seedMaster_rotateCovector_gradient_pair]
  ring

/-- The odd tensor projection of the symmetrized derivative of a gradient vanishes. -/
theorem seedMasterSymmGradient_gradient_odd_zero {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    (hj : 2 ≤ j.degree) {f : Function3} (hf : ContDiffOn ℝ 2 f U) :
    (∫ n : Angle, dot3 (seedMasterSymmGradient (fun i => flatFaceSpherePartial f i) n.val)
      (oddHarmonic (H.atMode j) n.val) ∂solid) = 0 := by
  rw [seedMasterSymmGradient_odd_adjoint hU hSphere H j hj
    (fun i => flatFaceSpherePartial_smoothOn hU (m := 1) hf i)]
  rw [seedSphere_gradient_oddCurl (Y := H.atMode j) hU hSphere (H.smooth j.degree j.component 2)
    (hf.of_le (by decide)), mul_zero]

end QG.Scalar.Laboratory
