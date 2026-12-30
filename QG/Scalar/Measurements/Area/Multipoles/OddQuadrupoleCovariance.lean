import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
import Mathlib.LinearAlgebra.CrossProduct

/-! Covariance of the spatial odd quadrupole contractions. An orthogonal
coordinate change carries the same determinant in both odd contractions. -/

noncomputable section
open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix InnerProductSpace

namespace QG.Scalar.Laboratory

open private oddQuadraticScreen from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private def standardFrame := EuclideanSpace.basisFun Axis ℝ

private def frameMatrix (S : Space3 ≃ₗᵢ[ℝ] Space3) : Mat3 :=
  S.toMatrix standardFrame.toBasis standardFrame.toBasis

private theorem frameMatrix_mulVec (S : Space3 ≃ₗᵢ[ℝ] Space3) (n : Space3) :
    frameMatrix S *ᵥ n.ofLp = (S n).ofLp :=
  (S.toLinearEquiv.toLinearMap).toMatrix_mulVec_repr standardFrame.toBasis standardFrame.toBasis n

private theorem frameMatrix_orthogonal (S : Space3 ≃ₗᵢ[ℝ] Space3) :
    frameMatrix S ∈ Matrix.orthogonalGroup Axis ℝ :=
  S.toMatrix_mem_unitaryGroup standardFrame standardFrame

private theorem frameMatrix_mul_transpose (S : Space3 ≃ₗᵢ[ℝ] Space3) :
    frameMatrix S * (frameMatrix S)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff Axis ℝ).mp (frameMatrix_orthogonal S)

private theorem frameMatrix_transpose_mul (S : Space3 ≃ₗᵢ[ℝ] Space3) :
    (frameMatrix S)ᵀ * frameMatrix S = 1 :=
  (Matrix.mem_orthogonalGroup_iff' Axis ℝ).mp (frameMatrix_orthogonal S)

private theorem frameMatrix_det_ne_zero (S : Space3 ≃ₗᵢ[ℝ] Space3) :
    (frameMatrix S).det ≠ 0 := by
  have h : (frameMatrix S).det * (frameMatrix S).det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using
      congrArg Matrix.det (frameMatrix_mul_transpose S)
  have hne : (frameMatrix S).det * (frameMatrix S).det ≠ 0 := h.trans_ne one_ne_zero
  exact (mul_ne_zero_iff.mp hne).1

private def pullScreen (R A : Mat3) : Mat3 := Rᵀ * A * R

private theorem pullScreen_mul {R : Mat3} (hR : R * Rᵀ = 1) (A B : Mat3) :
    pullScreen R (A * B) = pullScreen R A * pullScreen R B := by
  unfold pullScreen
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R Rᵀ, hR, one_mul]

private theorem pullScreen_sub (R A B : Mat3) :
    pullScreen R (A-B) = pullScreen R A - pullScreen R B := by
  simp only [pullScreen, Matrix.mul_sub, Matrix.sub_mul]

private theorem pullScreen_add (R A B : Mat3) :
    pullScreen R (A+B) = pullScreen R A + pullScreen R B := by
  simp only [pullScreen, Matrix.mul_add, Matrix.add_mul]

private theorem pullScreen_smul (R A : Mat3) (t : ℝ) :
    pullScreen R (t • A) = t • pullScreen R A := by
  simp only [pullScreen, Matrix.mul_smul, Matrix.smul_mul]

private theorem pullScreen_transpose (R A : Mat3) :
    pullScreen R Aᵀ = (pullScreen R A)ᵀ := by
  simp only [pullScreen, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem pullScreen_trace {R : Mat3} (hR : R * Rᵀ = 1) (A : Mat3) :
    (pullScreen R A).trace = A.trace := by
  unfold pullScreen
  rw [trace_mul_cycle, hR, one_mul]

private theorem dot3_trace (A B : Mat3) : dot3 A B = (Aᵀ * B).trace := by
  simp only [dot3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem pullScreen_dot3 {R : Mat3} (hR : R * Rᵀ = 1) (A B : Mat3) :
    dot3 (pullScreen R A) (pullScreen R B) = dot3 A B := by
  rw [dot3_trace, ← pullScreen_transpose, ← pullScreen_mul hR, pullScreen_trace hR, dot3_trace]

private theorem crossMatrix_apply_vec (x y : Axis → ℝ) :
    crossMatrix (WithLp.toLp 2 x) *ᵥ y = x ⨯₃ y := by
  funext i
  fin_cases i <;> simp [crossMatrix, Matrix.mulVec, dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

private theorem matrix_triple (R : Mat3) (v x y : Axis → ℝ) :
    (R *ᵥ v) ⬝ᵥ ((R *ᵥ x) ⨯₃ (R *ᵥ y)) =
      R.det * (v ⬝ᵥ (x ⨯₃ y)) := by
  have h : Matrix.of ![R *ᵥ v, R *ᵥ x, R *ᵥ y] = Matrix.of ![v,x,y] * Rᵀ := by
    ext a b
    fin_cases a <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [triple_product_eq_det]
  change (Matrix.of ![R *ᵥ v, R *ᵥ x, R *ᵥ y]).det = _
  rw [h, det_mul, det_transpose, triple_product_eq_det, mul_comm]
  rfl

private theorem pullScreen_cross (S : Space3 ≃ₗᵢ[ℝ] Space3) (n : Space3) :
    pullScreen (frameMatrix S) (crossMatrix (S n)) =
      (frameMatrix S).det • crossMatrix n := by
  let R := frameMatrix S
  have hvec (w : Axis → ℝ) :
      pullScreen R (crossMatrix (S n)) *ᵥ w = (R.det • crossMatrix n) *ᵥ w := by
    funext a
    rw [← single_one_dotProduct a (pullScreen R (crossMatrix (S n)) *ᵥ w),
      ← single_one_dotProduct a ((R.det • crossMatrix n) *ᵥ w)]
    let v : Axis → ℝ := Pi.single a 1
    change v ⬝ᵥ (pullScreen R (crossMatrix (S n)) *ᵥ w) =
      v ⬝ᵥ ((R.det • crossMatrix n) *ᵥ w)
    rw [pullScreen, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, Matrix.smul_mulVec, dotProduct_smul]
    change (R *ᵥ v) ⬝ᵥ (crossMatrix (WithLp.toLp 2 (S n).ofLp) *ᵥ (R *ᵥ w)) =
      R.det * (v ⬝ᵥ (crossMatrix (WithLp.toLp 2 n.ofLp) *ᵥ w))
    rw [crossMatrix_apply_vec, crossMatrix_apply_vec, ← frameMatrix_mulVec]
    exact matrix_triple R v n.ofLp w
  ext a b
  have h := congrFun (hvec (Pi.single b 1)) a
  simpa only [mulVec_single_one, col_apply] using h

private theorem pullScreen_Project (S : Space3 ≃ₗᵢ[ℝ] Space3) (n : Space3) :
    pullScreen (frameMatrix S) (Project (S n)) = Project n := by
  let R := frameMatrix S
  have hv : Rᵀ *ᵥ (S n).ofLp = n.ofLp := by
    rw [← frameMatrix_mulVec, mulVec_mulVec, frameMatrix_transpose_mul, one_mulVec]
  have hp (v : Space3) : Project v = 1 - (‖v‖^2)⁻¹ • vecMulVec v.ofLp v.ofLp := by
    ext a b
    simp only [Project, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Matrix.one_apply, kr]
    ring
  rw [hp, hp, pullScreen_sub, pullScreen_smul, S.norm_map]
  unfold pullScreen
  rw [Matrix.mul_one, frameMatrix_transpose_mul, mul_vecMulVec, vecMulVec_mul, hv]
  rw [← mulVec_transpose, hv]

private theorem pullScreen_TTproject (S : Space3 ≃ₗᵢ[ℝ] Space3) (n : Space3) (A : Mat3) :
    pullScreen (frameMatrix S) (TTproject (S n) A) =
      TTproject n (pullScreen (frameMatrix S) A) := by
  have hR := frameMatrix_mul_transpose S
  unfold TTproject
  dsimp only
  rw [pullScreen_sub, pullScreen_mul hR, pullScreen_mul hR, pullScreen_smul, pullScreen_Project]
  congr 2
  rw [← pullScreen_Project S n, ← pullScreen_mul hR, pullScreen_trace hR]

private theorem pullScreen_oddQuadraticScreen (S : Space3 ≃ₗᵢ[ℝ] Space3)
    (Q : Mat3) (n : Space3) :
    pullScreen (frameMatrix S) (oddQuadraticScreen Q (S n)) =
      (frameMatrix S).det • oddQuadraticScreen (pullScreen (frameMatrix S) Q) n := by
  let R := frameMatrix S
  have hR := frameMatrix_mul_transpose S
  have he : pullScreen R (crossMatrix (S n) * TTproject (S n) ((2 : ℝ) • Q)) =
      R.det • (crossMatrix n * TTproject n ((2 : ℝ) • pullScreen R Q)) := by
    rw [pullScreen_mul hR, pullScreen_cross, pullScreen_TTproject, pullScreen_smul,
      Matrix.smul_mul]
  unfold oddQuadraticScreen
  dsimp only
  rw [pullScreen_smul, pullScreen_add, pullScreen_transpose, he,
    Matrix.transpose_smul, ← smul_add, smul_comm]

private theorem dot3_scale_right (Z A : Mat3) (t : ℝ) :
    dot3 Z (t • A) = t * dot3 Z A := by
  rw [dot3_trace, Matrix.mul_smul, Matrix.trace_smul, dot3_trace, smul_eq_mul]

/-- The rotated tensor screen pairs with the same orientation factor as
the mixed Cartesian component. -/
theorem oddQuadraticScreen_framePair (S : Space3 ≃ₗᵢ[ℝ] Space3)
    (Q Z : Mat3) (n : Space3) :
    dot3 Z (oddQuadraticScreen Q (S n)) = (frameMatrix S).det *
      dot3 (pullScreen (frameMatrix S) Z)
        (oddQuadraticScreen (pullScreen (frameMatrix S) Q) n) := by
  rw [← pullScreen_dot3 (frameMatrix_mul_transpose S) Z, pullScreen_oddQuadraticScreen,
    dot3_scale_right]

private def mixedQuadraticEntry (Q Z : Mat3) (n : Space3) : ℝ :=
  (Z *ᵥ n.ofLp) ⬝ᵥ ((-crossMatrix n) *ᵥ ((2 : ℝ) • (Q *ᵥ n.ofLp)))

/-- Under change of coordinates the odd mixed component has exactly the
determinant factor of the harmonic screen. -/
theorem mixedQuadraticEntry_frame (S : Space3 ≃ₗᵢ[ℝ] Space3)
    (Q Z : Mat3) (n : Space3) :
    mixedQuadraticEntry Q Z (S n) =
      (frameMatrix S).det * mixedQuadraticEntry (pullScreen (frameMatrix S) Q)
        (pullScreen (frameMatrix S) Z) n := by
  let R := frameMatrix S
  have hR := frameMatrix_mul_transpose S
  have hpush (A : Mat3) : A * R = R * pullScreen R A := by
    unfold pullScreen
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R Rᵀ, hR, one_mul]
  have hcross : crossMatrix (S n) * R = R * (R.det • crossMatrix n) := by
    rw [← pullScreen_cross S, ← hpush]
  have hdot (u v : Axis → ℝ) : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, frameMatrix_transpose_mul, one_mulVec]
  let v := pullScreen R Z *ᵥ n.ofLp
  let w := (2 : ℝ) • (pullScreen R Q *ᵥ n.ofLp)
  have hz : Z *ᵥ (S n).ofLp = R *ᵥ v := by
    rw [← frameMatrix_mulVec, mulVec_mulVec, hpush, ← mulVec_mulVec]
  have hq : (2 : ℝ) • (Q *ᵥ (S n).ofLp) = R *ᵥ w := by
    rw [← frameMatrix_mulVec, mulVec_mulVec, hpush, ← mulVec_mulVec, mulVec_smul]
  have hneg : (-crossMatrix (S n)) * R =
      R * (R.det • (-crossMatrix n)) := by
    rw [neg_mul, hcross, ← mul_neg, smul_neg]
  unfold mixedQuadraticEntry
  rw [hz, hq, mulVec_mulVec w (-crossMatrix (S n)) R, hneg,
    ← mulVec_mulVec w R (R.det • (-crossMatrix n)), hdot, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

end QG.Scalar.Laboratory
