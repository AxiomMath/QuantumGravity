import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

/-! Screen rotation at the ray and momentum for every tensor degree. -/

noncomputable section
open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers QG.Scalar.Laboratory
open scoped Matrix

namespace QG.Scalar.Measurements.Area.Cone

open private project_transpose crossMatrix_mul_project from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private opticalPlaneMap_rotate from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
open private tensorScale tensorHarmonic_of_polar tensorHarmonic_of_rotated
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

private def polarCompanion (j : ModeIndex) (h : 2 ≤ j.degree) : ModeIndex :=
  ⟨.polar, j.degree, j.component, fun _ => h⟩

private theorem polarCompanion_tensor_eq (H : Harmonics) (j : ModeIndex)
    (hj : j.type = .odd) (n : Angle) :
    tensorHarmonic H j n.val =
      crossMatrix n.val * tensorHarmonic H (polarCompanion j (j.high (by simp [hj]))) n.val := by
  rw [tensorHarmonic_of_rotated H j (by simp [hj]), tensorHarmonic_of_polar H _ rfl,
    Matrix.mul_smul]
  rfl

/-- The odd optical plane symbol is the negative of the polar symbol with the
momentum tensor rotated about its own positive propagation direction. -/
theorem odd_opticalPlane_eq_polar (H : Harmonics) (j : ModeIndex) (hj : j.type = .odd)
    (n m : Angle) {Z : Mat3} (hZ : m.val.ofLp ᵥ* Z = 0) :
    let A := opticalPlaneMap n.val m.val
    let q := polarCompanion j (j.high (by simp [hj]))
    dot3 (tensorHarmonic H j n.val) (A * Z * Aᵀ) =
      -dot3 (tensorHarmonic H q n.val) (A * (crossMatrix m.val * Z) * Aᵀ) := by
  intro A q
  let S := tensorHarmonic H q n.val
  let P := Project n.val
  let C := crossMatrix n.val
  let R := crossMatrix m.val
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hm := mem_sphere_zero_iff_norm.mp m.property
  have hS : P * S = S := by
    dsimp only [P, S]
    rw [tensorHarmonic_of_polar H q rfl, Matrix.mul_smul]
    exact congrArg (tensorScale q • ·)
      (project_mul_ttproject n.val hn (cartesianHessian (H.atMode q) n.val))
  have hCZ : C * A * Z = P * A * R * Z := by
    apply sub_eq_zero.mp
    rw [← sub_mul, opticalPlaneMap_rotate n.val m.val hn hm, vecMulVec_mul, hZ]
    ext i k
    simp [vecMulVec]
  have hCZT : C * (A * Z * Aᵀ) = P * (A * (R * Z) * Aᵀ) := by
    simpa only [Matrix.mul_assoc] using congrArg (fun B : Mat3 => B * Aᵀ) hCZ
  have hST : Sᵀ * P = Sᵀ := by
    simpa only [transpose_mul, show Pᵀ = P from project_transpose n.val hn] using
      congrArg Matrix.transpose hS
  rw [polarCompanion_tensor_eq H j hj n]
  change dot3 (C * S) (A * Z * Aᵀ) = -dot3 S (A * (R * Z) * Aᵀ)
  rw [dot3_eq_trace, dot3_eq_trace, transpose_mul, show Cᵀ = -C from crossMatrix_transpose n.val,
    Matrix.mul_neg, neg_mul, trace_neg, Matrix.mul_assoc, hCZT, ← Matrix.mul_assoc, hST]

end QG.Scalar.Measurements.Area.Cone
