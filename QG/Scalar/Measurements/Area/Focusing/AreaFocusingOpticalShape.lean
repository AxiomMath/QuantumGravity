import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalRiccati

/-! Relating the Jacobi rate to the physical determinant-normalized shape. -/

noncomputable section

open Filter Matrix QG.ScalarModel
open QG.Geometry (MatVariation)
open scoped Topology

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 450000 in
/-- On a padded two-dimensional screen, the logarithmic rate of the
Jacobi matrix is conjugate to the sum of the expansion and the normalized
shape rate. The input rate equality is the derivative of the padded Gram
matrix (r^2 CP+(1-P)). -/
theorem affineJacobi_opticalShape {M V P C D : Mat3} {r dr : ℝ}
    (hM : IsUnit M.det) (hC : IsUnit C.det) (hr : 0 < r)
    (hP : P * P = P) (hRank : P.trace = 2)
    (hGram : Mᵀ * M = r^2 • (C * P) + (1-P))
    (hRate : (2 : ℝ) • (Mᵀ * V) = (2*r*dr) • (C * P) + r^2 • D)
    (hXl : P * (C⁻¹ * D) = C⁻¹ * D) (hXr : (C⁻¹ * D) * P = C⁻¹ * D)
    (hTrace : (C⁻¹ * D).trace = 0) :
    ((V * M⁻¹) * (V * M⁻¹)).trace =
      (2 * dr / r)^2 / 2 + ((C⁻¹ * D) * (C⁻¹ * D)).trace / 4 := by
  let X := C⁻¹ * D
  let L := (dr/r) • P + (1/2 : ℝ) • X
  have hCX : C * X = D := by
    simp only [X, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC, Matrix.one_mul]
  have hGP : (Mᵀ * M) * P = r^2 • (C * P) := by
    rw [hGram]
    simp only [add_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc, hP, sub_self, add_zero]
  have hGX : (Mᵀ * M) * X = r^2 • D := by
    rw [hGram]
    simp only [add_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      show P * X = X from hXl, sub_self, add_zero, hCX]
  have hCoeff : (dr/r) * r^2 = r*dr := by field_simp
  have hGL : (Mᵀ * M) * L = Mᵀ * V := by
    change (Mᵀ * M) * ((dr/r) • P + (1/2 : ℝ) • X) = _
    have he : Mᵀ * V = (1/2 : ℝ) • ((2 : ℝ) • (Mᵀ * V)) := by
      rw [smul_smul]
      norm_num
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, hGP, hGX, he, hRate, smul_add,
      smul_smul, smul_smul, smul_smul, hCoeff]
    ring_nf
  have hMt : IsUnit Mᵀ.det := by simpa only [Matrix.det_transpose] using hM
  have hML : M * L = V := by
    have h := congrArg (Mᵀ⁻¹ * ·) hGL
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMt, Matrix.one_mul] using h
  have hL : M⁻¹ * V = L := by
    rw [← hML, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
  calc
    ((V * M⁻¹) * (V * M⁻¹)).trace = ((M⁻¹ * V) * (M⁻¹ * V)).trace := by
      rw [Matrix.mul_assoc V M⁻¹ (V * M⁻¹), Matrix.trace_mul_comm V]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hL]
      exact affineScreen_optical_square hP hRank hXl hXr hTrace (by ring)

end QG.Scalar.Laboratory

namespace QG.Scalar.Laboratory

/-- Differentiate the padded physical Gram identity. The symmetry of the
cross term is the zero-twist condition for the original angular family. -/
theorem affineJacobi_gram_rate {M C : ℝ → Mat3} {V D P : Mat3} {R : ℝ → ℝ} {dr : ℝ}
    (hM : MatVariation M V) (hC : MatVariation C D) (hR : HasDerivAt R dr 0)
    (hD : D * P = D) (hTwist : Vᵀ * M 0 = (M 0)ᵀ * V)
    (hGram : (fun s => (M s)ᵀ * M s) =ᶠ[𝓝 0]
      fun s => (R s)^2 • (C s * P) + (1-P)) :
    (2 : ℝ) • ((M 0)ᵀ * V) = (2 * R 0 * dr) • (C 0 * P) + (R 0)^2 • D := by
  have hMt : MatVariation (fun s => (M s)ᵀ) Vᵀ := fun i j => hM j i
  have hLeft := hMt.mul hM
  have hCp : MatVariation (fun s => C s * P) D := by
    have h := hC.mul (MatVariation.const P)
    rwa [mul_zero, add_zero, hD] at h
  have hRight : MatVariation (fun s => (R s)^2 • (C s * P) + (1-P))
      ((2 * R 0 * dr) • (C 0 * P) + (R 0)^2 • D) := by
    intro i j
    have hSq : HasDerivAt (fun s => (R s)^2) (2*R 0*dr) 0 := by
      convert hR.pow 2 using 1
      ring
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply] using
      (hSq.mul (hCp i j)).add_const ((1-P) i j)
  ext i j
  have hEq : (fun s => ((M s)ᵀ * M s) i j) =ᶠ[𝓝 0]
      fun s => ((R s)^2 • (C s * P) + (1-P)) i j :=
    hGram.mono fun _ h => congrArg (fun B : Mat3 => B i j) h
  have h := (hLeft i j).unique ((hRight i j).congr_of_eventuallyEq hEq)
  rw [hTwist, ← two_smul ℝ ((M 0)ᵀ * V)] at h
  exact h

end QG.Scalar.Laboratory

namespace QG.Scalar.Laboratory

/-- Equality of the physical radius and the positive square root of the
oriented padded Jacobi determinant. -/
theorem affineJacobi_radius_of_padded_gram {D M : Mat3}
    (hGram : Mᵀ * M = D) (hDet : 0 < M.det) :
    Real.sqrt (Real.sqrt D.det) = Real.sqrt M.det := by
  rw [← hGram, Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq hDet.le]

end QG.Scalar.Laboratory
