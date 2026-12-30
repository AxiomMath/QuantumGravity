import QG.Scalar.Scattering.Reserves.PhysicalAxialAction

/-! A proper frame with prescribed third axis and transport of axial reversal. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Binding BindingInternalRotation
open scoped Matrix

namespace QG.Scalar.Scattering

open private physicalAxialFrame physicalAxialFrame_spatial
  from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private spatial_axis spatial_mul spatial_inv from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

private def poleAxisCycleMatrix : Matrix Axis Axis ℝ :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private def poleAxisCycle : VacancySO3 := by
  refine ⟨poleAxisCycleMatrix, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [poleAxisCycleMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · norm_num [Matrix.det_fin_three, poleAxisCycleMatrix]

private theorem poleAxisCycle_apply : spatial poleAxisCycle (axis 2) = axis 0 := by
  ext i
  rw [spatial_axis]
  fin_cases i <;> norm_num [poleAxisCycle, poleAxisCycleMatrix, axis]

/-- A proper frame whose third column is the direction of the given momentum. -/
theorem exists_poleDirection (p : Space3) (hp : p ≠ 0) :
    ∃ G : VacancySO3, p = ‖p‖ • spatial G (axis 2) := by
  refine ⟨physicalAxialFrame p * poleAxisCycle, ?_⟩
  rw [spatial_mul, LinearIsometryEquiv.trans_apply, poleAxisCycle_apply,
    physicalAxialFrame_spatial p hp 0]
  exact (NormedSpace.norm_smul_normalize p).symm

/-- An axial reversal conjugated by the pole frame reverses the momentum,
and its inverse does as well. -/
theorem poleDirection_conjugate {p : Space3} (G H : VacancySO3)
    (hp : p = ‖p‖ • spatial G (axis 2)) (hH : spatial H (axis 2) = -axis 2) :
    spatial (G * H * G⁻¹) p = -p ∧ -(spatial (G * H * G⁻¹)).symm p = p := by
  have hneg : spatial (G * H * G⁻¹) p = -p := calc
    _ = spatial (G * H * G⁻¹) (‖p‖ • spatial G (axis 2)) :=
      congrArg (spatial (G * H * G⁻¹)) hp
    _ = -(‖p‖ • spatial G (axis 2)) := by
      simp only [spatial_mul, spatial_inv, LinearIsometryEquiv.trans_apply, map_smul,
        LinearIsometryEquiv.symm_apply_apply, hH, map_neg, smul_neg]
    _ = -p := congrArg Neg.neg hp.symm
  refine ⟨hneg, (spatial (G * H * G⁻¹)).injective ?_⟩
  simp only [map_neg, LinearIsometryEquiv.apply_symm_apply, hneg]

end QG.Scalar.Scattering
