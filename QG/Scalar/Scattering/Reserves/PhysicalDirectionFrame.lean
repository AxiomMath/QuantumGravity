import QG.Scalar.Scattering.Reserves.PhysicalFibreClassMate

/-! Coordinates for the physical axial little group and for reversal in
those coordinates. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Scalar.Binding
open scoped Classical Matrix InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open private physicalAxialFrame physicalAxialFrame_spatial physicalAxialFrame_measurable
  physicalAxialFrame_col standardAxial axialMatrix from QG.Scalar.Scattering.Reserves.PhysicalAxialAction
open private spatial_axis spatial_mul spatial_inv from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private reserveMomentumAxes from QG.Scalar.Scattering.Reserves.ReserveAxialMeasurableFrame

/-- The same oriented frame used by the physical axial action. -/
abbrev physicalDirectionFrame : Space3 → VacancySO3 := physicalAxialFrame

abbrev physicalDirectionRotation (P : Space3) : InternalFibre ≃ₗᵢ[ℂ] InternalFibre :=
  representation (physicalDirectionFrame P)

theorem physicalDirectionFrame_measurable : Measurable physicalDirectionFrame :=
  physicalAxialFrame_measurable

theorem directionRepresentation_mul (g h : VacancySO3) (v : InternalFibre) :
    representation (g * h) v = representation g (representation h v) := by
  rw [map_mul]
  rfl

theorem directionRepresentation_inv (g : VacancySO3) :
    representation g⁻¹ = (representation g).symm := map_inv representation g

theorem physicalDirectionFrame_axis {P : Space3} (hP : P ≠ 0) :
    spatial (physicalDirectionFrame P) (axis 0) = NormedSpace.normalize P :=
  physicalAxialFrame_spatial P hP 0

theorem physicalDirectionFrame_scale_axis {P : Space3} (hP : P ≠ 0) :
    ‖P‖ • spatial (physicalDirectionFrame P) (axis 0) = P := by
  rw [physicalDirectionFrame_axis hP, NormedSpace.norm_smul_normalize]

/-- The rotations comparing the chosen frames carry equal-radius points
into one another exactly. -/
theorem physicalDirectionFrame_transport {P Q : Space3} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hNorm : ‖P‖ = ‖Q‖) :
    spatial (physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹) P = Q := by
  calc
    _ = spatial (physicalDirectionFrame Q * (physicalDirectionFrame P)⁻¹)
        (‖P‖ • spatial (physicalDirectionFrame P) (axis 0)) :=
      congrArg _ (physicalDirectionFrame_scale_axis hP).symm
    _ = Q := by
      rw [spatial_mul, spatial_inv, LinearIsometryEquiv.trans_apply, map_smul,
        LinearIsometryEquiv.symm_apply_apply, map_smul, hNorm, physicalDirectionFrame_scale_axis hQ]

/-- The proper half-turn taking the first coordinate axis to its negative
and leaving the first transverse axis fixed. -/
def physicalDirectionFlip : VacancySO3 := by
  let d : Axis → ℝ := ![-1, 1, -1]
  refine ⟨Matrix.diagonal d, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [d]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num [d]

theorem physicalDirectionFlip_mul_self : physicalDirectionFlip * physicalDirectionFlip = 1 := by
  apply Subtype.ext
  change Matrix.diagonal (![-1, 1, -1] : Axis → ℝ) * Matrix.diagonal (![-1, 1, -1] : Axis → ℝ) = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- Off zero, reversal of momentum right-multiplies the frame by the
fixed half-turn. -/
theorem physicalDirectionFrame_neg {P : Space3} (hP : P ≠ 0) :
    physicalDirectionFrame (-P) = physicalDirectionFrame P * physicalDirectionFlip := by
  apply Subtype.ext
  ext i j
  change (physicalDirectionFrame (-P)).val i j =
    ((physicalDirectionFrame P).val * Matrix.diagonal (![-1, 1, -1] : Axis → ℝ)) i j
  rw [Matrix.mul_diagonal, physicalAxialFrame_col (-P) (neg_ne_zero.mpr hP), physicalAxialFrame_col P hP]
  fin_cases j
  · change NormedSpace.normalize (-P) i = NormedSpace.normalize P i * (-1)
    rw [NormedSpace.normalize_neg, PiLp.neg_apply, mul_neg, mul_one]
  · change reservePlaneE (-P) i = reservePlaneE P i * 1
    rw [reservePlaneE_neg, mul_one]
  · change reservePlaneF (-P) i = reservePlaneF P i * (-1)
    rw [reservePlaneF_neg, PiLp.neg_apply, mul_neg, mul_one]

abbrev standardDirectionAxial : AxialParameter → VacancySO3 := standardAxial

/-- Every proper rotation fixing the first coordinate axis is an axial
rotation, with the orientation of the standard axial matrix. -/
theorem exists_standardAxial_of_spatial_axis_fixed (g : VacancySO3)
    (hg : spatial g (axis 0) = axis 0) : ∃ t : AxialParameter, g = standardDirectionAxial t := by
  let M := g.val
  have hOrtho := (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  have hDet : M.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2
  have hCol (i : Axis) : M i 0 = axis 0 i := by
    change g.val i 0 = axis 0 i
    rw [← spatial_axis g i 0, hg]
  have h00 : M 0 0 = 1 := by simpa [axis] using hCol 0
  have h10 : M 1 0 = 0 := by simpa [axis] using hCol 1
  have h20 : M 2 0 = 0 := by simpa [axis] using hCol 2
  have hCols : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp hOrtho
  have h01 : M 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h00, h10, h20] using
      congrArg (fun m : Matrix Axis Axis ℝ => m 0 1) hCols
  have h02 : M 0 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h00, h10, h20] using
      congrArg (fun m : Matrix Axis Axis ℝ => m 0 2) hCols
  have hUnit : M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h01, pow_two] using
      congrArg (fun m : Matrix Axis Axis ℝ => m 1 1) hCols
  have hDot : M 1 1 * M 1 2 + M 2 1 * M 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, h01] using
      congrArg (fun m : Matrix Axis Axis ℝ => m 1 2) hCols
  have hArea : M 1 1 * M 2 2 - M 1 2 * M 2 1 = 1 := by
    simpa [Matrix.det_fin_three, h00, h01, h02, h10, h20] using hDet
  have h12 : M 1 2 = -M 2 1 := by
    linear_combination M 1 1 * hDot - M 2 1 * hArea - M 1 2 * hUnit
  have h22 : M 2 2 = M 1 1 := by
    linear_combination M 2 1 * hDot + M 1 1 * hArea - M 2 2 * hUnit
  let z : Circle := ⟨⟨M 1 1, M 2 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def, Complex.normSq_apply]
    simpa [pow_two] using congrArg Real.sqrt hUnit⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective z
  have hC : axialCircle t = z := (AddCircle.homeomorphCircle_apply one_ne_zero t).symm.trans ht
  refine ⟨t, ?_⟩
  apply Subtype.ext
  change M = axialMatrix t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialMatrix, hC, z, h00, h01, h02, h10, h20, h12, h22]

/-- Comparing the chosen frames before and after a rotation leaves an axial
rotation in standard coordinates. -/
theorem physicalDirectionFrame_change (g : VacancySO3) {P : Space3} (hP : P ≠ 0) :
    ∃ t : AxialParameter,
      (physicalDirectionFrame (spatial g P))⁻¹ * g * physicalDirectionFrame P = standardDirectionAxial t := by
  apply exists_standardAxial_of_spatial_axis_fixed
  have hQ : spatial g P ≠ 0 := fun h => hP ((spatial g).injective (h.trans (map_zero _).symm))
  have hNorm := (spatial g).norm_map P
  have hTransport : spatial g (spatial (physicalDirectionFrame P) (axis 0)) =
      spatial (physicalDirectionFrame (spatial g P)) (axis 0) := by
    rw [physicalDirectionFrame_axis hP, physicalDirectionFrame_axis hQ]
    simp only [NormedSpace.normalize, map_smul, hNorm]
  simp only [spatial_mul, spatial_inv, LinearIsometryEquiv.trans_apply, hTransport,
    LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Scattering
