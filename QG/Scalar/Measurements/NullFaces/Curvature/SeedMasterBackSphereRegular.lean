import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereDoubleDiv
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereHess

/-! Regularity and low-degree vanishing of the physical angular fields. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private seedMasterSphere_scalar_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
open private seedMasterSphere_vector_smooth seedMasterSphere_evenVector
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereVector
open private seedMasterSphere_tensor_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereDoubleDiv
open private seedMasterSphere_scalarHess_atPole seedMasterSphere_evenTensor_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereHess

set_option autoImplicit false

theorem seedMasterSphereScalar_contDiff (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    ContDiff ℝ 3 (seedMasterSphereScalar H j O) :=
  seedMasterSphere_scalar_smooth H j O

theorem seedMasterSphereVector_contDiffAt (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ContDiffAt ℝ 2 (seedMasterSphereVector H j O 2) p ∧
      ContDiffAt ℝ 2 (seedMasterSphereVector H j O 3) p :=
  seedMasterSphere_vector_smooth H j O p

theorem seedMasterSphereTensor_contDiffAt (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    ContDiffAt ℝ 2 (seedMasterSphereTensor H j O 2 2) p ∧
      ContDiffAt ℝ 2 (seedMasterSphereTensor H j O 2 3) p :=
  seedMasterSphere_tensor_smooth H j O p

theorem seedMasterSphere_evenVector_eq_d4 (H : Harmonics) {j : ModeIndex}
    (hj : j.type ≠ .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) (i : Index) :
    seedMasterSphereVector H j O i = d4 (seedMasterSphereScalar H j O) i :=
  seedMasterSphere_evenVector H hj O i

theorem seedMasterSphere_evenTensor_low (H : Harmonics) {j : ModeIndex}
    (hj : j.type ≠ .odd) (hl : j.degree < 2) (O : Space3 ≃ₗᵢ[ℝ] Space3) (i b : Index) :
    seedMasterSphereTensor H j O i b = 0 := by
  funext p
  simp [seedMasterSphereTensor,flatRicciTensorChart,seedMasterSphereBlock,hj,seedSphere_low_hess H j hl]

theorem seedMasterSphere_scalar_diag_atPole (H : Harmonics) {j : ModeIndex}
    (hj : j.type ≠ .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let Y := seedMasterSphereScalar H j O
    d4 (d4 Y 2) 2 p - d4 (d4 Y 3) 3 p = seedMasterSphereTensor H j O 2 2 p := by
  dsimp only
  rw [seedMasterSphere_evenTensor_eq H hj O]
  exact (seedMasterSphere_scalarHess_atPole H j O u r).2

end QG.Scalar.Laboratory
