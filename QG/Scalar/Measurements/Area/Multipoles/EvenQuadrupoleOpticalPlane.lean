import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

/-! The polar and odd contractions of the same linear optical plane tensor. -/

noncomputable section
open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Matrix

namespace QG.Scalar.Laboratory

/-- The first allowed polar tensor row in the canonical mode index. -/
def polarQuadrupoleMode (j : Fin 5) : ModeIndex := ⟨.polar, 2, j, fun _ => le_rfl⟩

open private project_as_rank_one project_transpose crossMatrix_mul_project
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private quadrupoleMatrix quadrupoleMatrix_symm oddQuadHessian_eq oddQuadraticScreen
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private theorem polarQuadrupole_tensorHarmonic_eq (H : Harmonics) (j : Fin 5) (n : Space3) :
    tensorHarmonic H (polarQuadrupoleMode j) n =
      Real.sqrt (1 / 12) • TTproject n ((2 : ℝ) • quadrupoleMatrix H j) := by
  have hh : sphereHess (H.atMode (polarQuadrupoleMode j)) n =
      TTproject n ((2 : ℝ) • quadrupoleMatrix H j) := by
    change TTproject n (QG.Scalar.Barriers.cartesianHessian
      (H.atMode (oddQuadrupoleMode j)) n) = _
    rw [oddQuadHessian_eq]
  have hNorm : 2 / (angular (polarQuadrupoleMode j) * (angular (polarQuadrupoleMode j) - 2)) =
      1 / 12 := by norm_num [angular, polarQuadrupoleMode]
  unfold tensorHarmonic
  rw [hh]
  dsimp only
  rw [hNorm]
  rfl

/-- Rotation of the polar screen in the positive orientation about `n` gives
the signed canonical odd screen. -/
theorem oddQuadrupole_tensorHarmonic_eq_rotate_polar (H : Harmonics) (j : Fin 5)
    (n : Space3) (hn : ‖n‖ = 1) :
    tensorHarmonic H (oddQuadrupoleMode j) n =
      crossMatrix n * tensorHarmonic H (polarQuadrupoleMode j) n := by
  rw [oddQuadrupole_tensorHarmonic_eq, polarQuadrupole_tensorHarmonic_eq, Matrix.mul_smul]
  unfold oddQuadraticScreen
  dsimp only
  rw [crossMatrix_ttproject_symm n hn _ (by
    rw [transpose_smul, (quadrupoleMatrix_symm H j).eq])]
  have hHalf (M : Mat3) : (2 : ℝ)⁻¹ • (M + M) = M := by
    rw [← two_smul ℝ, smul_smul]
    norm_num
  rw [hHalf]

/-- The screen map for a unit propagation direction `m` and an incoming
generator `(-1,n)`. Its scalar factor is the affine frequency in units of
the positive momentum length. -/
def opticalPlaneMap (n m : Space3) : Mat3 :=
  (1 + ((fun i => n i) ⬝ᵥ (fun i => m i))) • (1 : Mat3) -
    vecMulVec (fun i => m i) (fun i => n i)

/-- On transverse input columns, the optical map intertwines the
positively oriented screen rotations at the momentum and the ray. -/
private theorem opticalPlaneMap_rotate (n m : Space3) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    crossMatrix n * opticalPlaneMap n m - Project n * opticalPlaneMap n m * crossMatrix m =
      vecMulVec (crossMatrix n *ᵥ (fun i => m i)) (fun i => m i) := by
  have hn' : ∑ i, n i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  have hm' : ∑ i, m i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hm, one_pow]
  rw [Fin.sum_univ_three] at hn' hm'
  rw [project_as_rank_one n hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [opticalPlaneMap, crossMatrix, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      vecMulVec_apply, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination m 0 * hn' - n 0 * hm'
    | linear_combination n 0 * hm' - m 0 * hn'
    | linear_combination m 1 * hn' - n 1 * hm'
    | linear_combination n 1 * hm' - m 1 * hn'
    | linear_combination m 2 * hn' - n 2 * hm'
    | linear_combination n 2 * hm' - m 2 * hn'

/-- The optical contraction of the original polar phase is the odd
contraction of the positively rotated transverse momentum tensor.
The identity applies to real and imaginary Fourier columns separately. -/
theorem polarQuadrupole_opticalPlane_eq_odd (H : Harmonics) (j : Fin 5)
    {n m : Space3} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) {Z : Mat3}
    (hZ : (fun i => m i) ᵥ* Z = 0) :
    let A := opticalPlaneMap n m
    dot3 (tensorHarmonic H (polarQuadrupoleMode j) n) (A * Z * Aᵀ) =
      dot3 (tensorHarmonic H (oddQuadrupoleMode j) n) (A * (crossMatrix m * Z) * Aᵀ) := by
  intro A
  let S := tensorHarmonic H (polarQuadrupoleMode j) n
  let P := Project n
  let C := crossMatrix n
  let R := crossMatrix m
  have hS : P * S = S := by
    dsimp only [P, S]
    rw [polarQuadrupole_tensorHarmonic_eq, Matrix.mul_smul, project_mul_ttproject n hn]
  have hCZ : C * A * Z = P * A * R * Z := by
    apply sub_eq_zero.mp
    rw [← sub_mul, opticalPlaneMap_rotate n m hn hm, vecMulVec_mul, hZ]
    ext i j
    simp [vecMulVec]
  have hCZT : P * (A * (R * Z) * Aᵀ) = C * (A * Z * Aᵀ) := by
    simpa only [Matrix.mul_assoc] using congrArg (fun B : Mat3 => B * Aᵀ) hCZ.symm
  have hCP : Cᵀ * P = Cᵀ := by
    dsimp only [C, P]
    rw [crossMatrix_transpose, neg_mul, crossMatrix_mul_project n hn]
  have hST : Sᵀ * P = Sᵀ := by
    simpa only [Matrix.transpose_mul, show Pᵀ = P from project_transpose n hn] using
      congrArg Matrix.transpose hS
  rw [oddQuadrupole_tensorHarmonic_eq_rotate_polar H j n hn]
  change dot3 S (A * Z * Aᵀ) = dot3 (C * S) (A * (R * Z) * Aᵀ)
  rw [dot3_eq_trace, dot3_eq_trace, Matrix.transpose_mul]
  calc
    _ = (Sᵀ * P * (A * Z * Aᵀ)).trace := by rw [hST]
    _ = (Sᵀ * (Cᵀ * C) * (A * Z * Aᵀ)).trace := by rw [crossMatrix_transpose_mul n hn]
    _ = (Sᵀ * Cᵀ * (P * (A * (R * Z) * Aᵀ))).trace := by
      rw [hCZT]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc (Sᵀ * Cᵀ), Matrix.mul_assoc Sᵀ Cᵀ P, hCP]


end QG.Scalar.Laboratory
