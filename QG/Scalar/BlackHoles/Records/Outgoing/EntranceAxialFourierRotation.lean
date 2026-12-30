import QG.ScalarModel.BlackHoles.DetectorAxes
import QG.Geometry.Constraints.SpatialSimilarity
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
import Mathlib.LinearAlgebra.CrossProduct

/-! Cartesian and Fourier covariance for the tensor transforms in the axial launch. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open SpatialSimilarity (mat)

set_option maxHeartbeats 900000

def axisRotation (U : Space3 ≃ₗᵢ[ℝ] Space3) : SpatialSimilarity :=
  ⟨U, 1, one_pos, 0⟩

private theorem axisRotation_point (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    (axisRotation U).point x = U.symm x := by
  simp [axisRotation, SpatialSimilarity.point, SpatialSimilarity.linear]

private theorem axisRotation_mulVec (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    (axisRotation U).R *ᵥ (fun i => x i) = fun i => U x i :=
  funext fun i => ((axisRotation U).rotation_vec x i).symm

private theorem axisRotation_rankOne (U : Space3 ≃ₗᵢ[ℝ] Space3) (x y : Space3) :
    (axisRotation U).mat (vecMulVec (fun i => x i) (fun i => y i)) =
      vecMulVec (fun i => U x i) (fun i => U y i) := by
  rw [SpatialSimilarity.mat, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    axisRotation_mulVec, axisRotation_mulVec]

private theorem axisRotation_project (U : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
    Project (U k) = (axisRotation U).mat (Project k) := by
  let T := axisRotation U
  have hP (x : Space3) : Project x = 1 - (‖x‖ ^ 2)⁻¹ • vecMulVec (fun i => x i) (fun i => x i) := by
    ext i j
    simp only [Project, kr, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hP (U k), hP k, U.norm_map]
  calc
    _ = 1 - (‖k‖ ^ 2)⁻¹ • T.mat (vecMulVec (fun i => k i) (fun i => k i)) := by
      rw [axisRotation_rankOne]
    _ = _ := by
      simp only [SpatialSimilarity.mat, Matrix.mul_sub, Matrix.sub_mul, mul_one,
        Matrix.mul_smul, Matrix.smul_mul, (axisRotation U).ortho']
      rfl

private theorem axisRotation_mat_mul (U : Space3 ≃ₗᵢ[ℝ] Space3) (X Y : Mat3) :
    (axisRotation U).mat X * (axisRotation U).mat Y = (axisRotation U).mat (X * Y) := by
  let T := axisRotation U
  change (T.R * X * T.Rᵀ) * (T.R * Y * T.Rᵀ) = T.R * (X * Y) * T.Rᵀ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T.Rᵀ, ← Matrix.mul_assoc T.Rᵀ, T.ortho, one_mul]
  simp only [Matrix.mul_assoc]

private theorem axisRotation_trace (U : Space3 ≃ₗᵢ[ℝ] Space3) (X : Mat3) :
    ((axisRotation U).mat X).trace = X.trace := by
  let T := axisRotation U
  change (T.R * X * T.Rᵀ).trace = X.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, T.ortho, one_mul]

/-- The actual Cartesian TT projector is equivariant under every spatial isometry. -/
theorem entrance_TTproject_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (X : Mat3) :
    TTproject (U k) ((axisRotation U).mat X) = (axisRotation U).mat (TTproject k X) := by
  rw [TTproject, axisRotation_project, axisRotation_mat_mul, axisRotation_trace,
    axisRotation_mat_mul, TTproject]
  simp only [SpatialSimilarity.mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem transform_axis_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) (f : Function3) (k : Space3) :
    transform (f ∘ U.symm) (U k) = transform f k := by
  unfold transform
  congr 1
  let H : Space3 → ℂ := fun x => Complex.exp (-Complex.I * ⟪k, x⟫_ℝ) * f x
  have hInt := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun x => Complex.exp (-Complex.I * ⟪U k, x⟫_ℝ) * (f ∘ U.symm) x)
  simpa only [Function.comp_apply, U.inner_map_map, U.symm_apply_apply] using hInt.symm

/-- Fourier conjugation by the proper Cartesian rotation, before the TT projection. -/
private theorem tensor_fourier_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) (H : Metric3)
    (hH : ∀ i j, Integrable (fun x => H x i j)) (k : Space3) (i j : Axis) :
    transform (fun x => (axisRotation U).mat (H (U.symm x)) i j) (U k) =
      ∑ r, ∑ s, (((axisRotation U).R i r * (axisRotation U).R j s : ℝ) : ℂ) *
        transform (fun x => H x r s) k := by
  let T := axisRotation U
  rw [show (fun x => T.mat (H (U.symm x)) i j) = (fun x => T.mat (H x) i j) ∘ U.symm by rfl,
    transform_axis_rotation]
  have hentry (x : Space3) :
      T.mat (H x) i j = ∑ r, ∑ s, (T.R i r * T.R j s) * H x r s := by
    simp only [SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  let E (x : Space3) : ℂ := Complex.exp (-Complex.I * ⟪k, x⟫_ℝ)
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hNorm (x : Space3) : ‖E x‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  have hI (r s : Axis) : Integrable (fun x => E x * (H x r s : ℂ)) := by
    have h : Integrable (fun x => (H x r s : ℂ)) := Complex.ofRealCLM.integrable_comp (hH r s)
    refine h.congr' (hE.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by rw [norm_mul, hNorm, one_mul]
  let C (r s : Axis) : ℂ := (T.R i r * T.R j s : ℝ)
  have hIC (r s : Axis) : Integrable (fun x => C r s * (E x * (H x r s : ℂ))) :=
    (hI r s).const_mul _
  let K : ℂ := (((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) : ℂ)
  change K * (∫ x, E x * (T.mat (H x) i j : ℂ)) =
    ∑ r, ∑ s, C r s * (K * ∫ x, E x * (H x r s : ℂ))
  have heq (x : Space3) : E x * (T.mat (H x) i j : ℂ) =
      ∑ r, ∑ s, C r s * (E x * (H x r s : ℂ)) := by
    rw [hentry]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, C]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => hIC r s)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [integral_finsetSum _ (fun s _ => hIC r s), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [integral_const_mul]
  ring

/-- The actual Cartesian TT Fourier transform conjugates its two tensor indices. -/
theorem entrance_ttTransform_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) (H : Metric3)
    (hH : ∀ i j, Integrable (fun x => H x i j)) (k : Space3) (i j : Axis) :
    ttTransform (fun x => (axisRotation U).mat (H (U.symm x))) (U k) i j =
      ∑ r, ∑ s, (((axisRotation U).R i r * (axisRotation U).R j s : ℝ) : ℂ) *
        ttTransform H k r s := by
  let T := axisRotation U
  let H₁ := fun x => T.mat (H (U.symm x))
  let X := Matrix.of fun r s => (transform (fun x => H x r s) k).re
  let Y := Matrix.of fun r s => (transform (fun x => H x r s) k).im
  have hre : (Matrix.of fun r s => (transform (fun x => H₁ x r s) (U k)).re) = T.mat X := by
    ext r s
    change (transform (fun x => T.mat (H (U.symm x)) r s) (U k)).re = _
    rw [tensor_fourier_rotation U H hH]
    simp only [Matrix.of_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      X, SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have him : (Matrix.of fun r s => (transform (fun x => H₁ x r s) (U k)).im) = T.mat Y := by
    ext r s
    change (transform (fun x => T.mat (H (U.symm x)) r s) (U k)).im = _
    rw [tensor_fourier_rotation U H hH]
    simp only [Matrix.of_apply, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Y, SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  change ttTransform H₁ (U k) i j = _
  unfold ttTransform
  dsimp only
  rw [hre, him, entrance_TTproject_rotation, entrance_TTproject_rotation]
  simp only [SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

end QG.Scalar.Records
