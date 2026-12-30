import QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

/-! Determinant and trace identities for the original screen Jacobi matrix. -/

noncomputable section

open Filter Matrix QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.Geometry (MatVariation)

/-- The logarithmic derivative of a nonsingular Jacobi matrix satisfies
the trace of its Riccati equation. This includes the padded screen
representation, where the normal Jacobi entry is constant. -/
theorem affineJacobi_traceRiccati {M V : ℝ → Mat3} {T : Mat3}
    (hM : MatVariation M (V 0)) (hV : MatVariation V (T * M 0))
    (hDet : 0 < (M 0).det) :
    HasDerivAt (fun s => (V s * (M s)⁻¹).trace)
      (T.trace - ((V 0 * (M 0)⁻¹) * (V 0 * (M 0)⁻¹)).trace) 0 := by
  have h := hV.mul (hM.inv hDet)
  have hu : IsUnit (M 0).det := isUnit_iff_ne_zero.mpr hDet.ne'
  have hMatrix :
      T * M 0 * (M 0)⁻¹ + V 0 * -((M 0)⁻¹ * V 0 * (M 0)⁻¹) =
        T - (V 0 * (M 0)⁻¹) * (V 0 * (M 0)⁻¹) := by
    simp only [mul_neg, sub_eq_add_neg, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]
  rw [hMatrix] at h
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i i)

/-- The expansion of the area radius is the trace of the logarithmic
Jacobi rate. The determinant here is that of the oriented screen map,
so the radius is its positive square root. -/
theorem affineJacobi_radius_expansion {M : ℝ → Mat3} {V : Mat3}
    (hM : MatVariation M V) (hDet : 0 < (M 0).det) :
    let R := fun s => Real.sqrt (M s).det
    2 * deriv R 0 / R 0 = (V * (M 0)⁻¹).trace := by
  intro R
  have h := (hM.det hDet).sqrt hDet.ne'
  change HasDerivAt R _ 0 at h
  rw [h.deriv]
  have hPos := Real.sqrt_pos.mpr hDet
  change 2 * ((V * (M 0)⁻¹).trace * (M 0).det / (2 * Real.sqrt (M 0).det)) /
    Real.sqrt (M 0).det = _
  field_simp [hPos.ne']
  rw [Real.sq_sqrt hDet.le]

/-- On the two-dimensional screen, split the square of the logarithmic
rate into the expansion and the trace-free shape rate. This identity
uses the ambient three-dimensional matrices with zero normal rate. -/
theorem affineScreen_optical_square {P D : Mat3} {α θ : ℝ}
    (hP : P * P = P) (hRank : P.trace = 2) (hPD : P * D = D) (hDP : D * P = D)
    (hTrace : D.trace = 0) (hθ : θ = 2 * α) :
    let L := α • P + (1/2 : ℝ) • D
    (L * L).trace = θ^2/2 + (D * D).trace/4 := by
  intro L
  simp only [L, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hP, hPD, hDP,
    Matrix.trace_add, Matrix.trace_smul, hRank, hTrace, smul_eq_mul, hθ]
  ring

/-- Pass from the trace Riccati equation of the screen Jacobi matrix
to the geometric expansion law. The comparison of square traces uses
the symmetric deformation of the physical angular screen. -/
theorem affineJacobi_opticalExpansion {M V : ℝ → Mat3} {R : ℝ → ℝ} {T D : Mat3}
    (hM : MatVariation M (V 0)) (hV : MatVariation V (T * M 0))
    (hDet : 0 < (M 0).det)
    (hMatch : (fun s => 2 * deriv R s / R s) =ᶠ[𝓝 0] fun s => (V s * (M s)⁻¹).trace)
    (hSquare : ((V 0 * (M 0)⁻¹) * (V 0 * (M 0)⁻¹)).trace =
      (2 * deriv R 0 / R 0)^2 / 2 + (D * D).trace / 4) :
    HasDerivAt (fun s => 2 * deriv R s / R s)
      (-(2 * deriv R 0 / R 0)^2 / 2 + T.trace - (D * D).trace / 4) 0 := by
  have h := (affineJacobi_traceRiccati hM hV hDet).congr_of_eventuallyEq hMatch
  refine h.congr_deriv ?_
  rw [hSquare]
  ring

end QG.Scalar.Laboratory
