import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy

/-! Orthogonal covariance of label rays through the prescribed radial seed. -/

noncomputable section

open Filter MeasureTheory Matrix
open QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private pureRotation from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private actTT actTest from QG.Geometry.Constraints.LabelRotation
open private actSlice_fourier rotate_energyData from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false

private theorem rotate_label_amplitude (c : Constants) (U : Space3 ≃ₗᵢ[ℝ] Space3)
    (w : Label) : amplitude c.hbar ((pureRotation U).act w) =
      QG.Scalar.Laboratory.facePastRotateAmp U (amplitude c.hbar w) := by
  have hp : ((pureRotation U).act w).1 =
      (actTT (pureRotation U) w.1.1, actTest (pureRotation U) w.1.2) := rfl
  have hv : ((pureRotation U).act w).2 =
      (actTT (pureRotation U) w.2.1, actTest (pureRotation U) w.2.2) := by
    change (1 : ℝ)⁻¹ • ((actTT (pureRotation U) w.2.1, actTest (pureRotation U) w.2.2) : Slice) = _
    rw [inv_one, one_smul]
  have ha (v : Label) (k : Space3) : amplitude c.hbar v k =
      ((Real.sqrt (2 * c.hbar * ‖k‖) : ℂ)⁻¹) •
        ((‖k‖ : ℂ) • fourierSlice v.1 k + Complex.I • fourierSlice v.2 k) := by
    funext i
    simp only [amplitude, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _
  funext k
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, U.symm.norm_map, ha, hp, hv, actSlice_fourier,
    Matrix.mulVec_smul, Matrix.mulVec_add]

theorem stationSpherical_ray {c : Constants} {χ : Test} (hχ : Completion χ)
    {p : Param} {z : Label} (hz : Seed c χ p z)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (w : Label) :
    ∃ w' : Label, amplitude c.hbar w' = QG.Scalar.Laboratory.facePastRotateAmp U (amplitude c.hbar w) ∧
      ∀ a : ℝ, energyData c (z + a • w') =ᵐ[volume]
        QG.Scalar.Laboratory.facePastRotateAmp U (energyData c (z + a • w)) := by
  refine ⟨(pureRotation U).act w, rotate_label_amplitude c U w, ?_⟩
  intro a
  simp only [energyData_add, energyData_smul, rotate_energyData]
  filter_upwards [QG.Scalar.Laboratory.facePast_rotateAmp_seed U hχ hz] with k hk
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add,
    Matrix.mulVec_smul] at hk ⊢
  rw [hk]

end QG.Scalar.Measurements.Stations
