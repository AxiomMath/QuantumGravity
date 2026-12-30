import QG.ScalarModel.NullProfiles

/-! Coordinate check of the odd quadrupole's azimuthal average in a momentum
frame. The two independent entries of the transverse tensor are arbitrary. -/

noncomputable section

open Matrix
open QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Laboratory

private def screenMatrix (p q : ℝ) : Mat3 := !![p, q, 0; q, -p, 0; 0, 0, 0]

private def angularPoint (x y s : ℝ) : Space3 := WithLp.toLp 2 ![x, y, s]

/-- The contraction \(Z(n,-n\times(2Qn))\) in the frame with momentum
along the third axis. -/
def oddQuadrupoleMixedEntry (Q : Mat3) (p q x y s : ℝ) : ℝ :=
  let n := angularPoint x y s
  (screenMatrix p q *ᵥ (fun b => n b)) ⬝ᵥ
    ((-crossMatrix n) *ᵥ ((2 : ℝ) • (Q *ᵥ fun b => n b)))

/-- Four rigid quarter turns give the azimuthal average of the cubic
contraction. On the unit sphere \(x^2+y^2=1-s^2\). -/
theorem oddQuadrupoleMixedEntry_four_turns (Q : Mat3) (hQ : Q.IsSymm)
    (p q x y s : ℝ) :
    oddQuadrupoleMixedEntry Q p q x y s +
      oddQuadrupoleMixedEntry Q p q (-y) x s +
      oddQuadrupoleMixedEntry Q p q (-x) (-y) s +
      oddQuadrupoleMixedEntry Q p q y (-x) s =
    4 * s * (x^2 + y^2) * (2*p*Q 0 1 - q*(Q 0 0 - Q 1 1)) := by
  simp [oddQuadrupoleMixedEntry, angularPoint, screenMatrix, crossMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, smul_eq_mul]
  have h : Q 1 0 = Q 0 1 := congrFun (congrFun hQ 0) 1
  rw [h]
  ring

private def axialOddHessian (Q : Mat3) : Mat3 :=
  let u := angularPoint 0 0 1
  let E := crossMatrix u * TTproject u ((2 : ℝ) • Q)
  (2 : ℝ)⁻¹ • (E + Eᵀ)

/-- The undivided rotated Hessian in the frozen polarization convention.
The normalized degree-two entry divides it by the square root of twelve. -/
theorem axialOddHessian_screenPair (Q : Mat3) (hQ : Q.IsSymm) (p q : ℝ) :
    dot3 (screenMatrix p q) (axialOddHessian Q) =
      -4*p*Q 0 1 + 2*q*(Q 0 0 - Q 1 1) := by
  have h : Q 1 0 = Q 0 1 := congrFun (congrFun hQ 0) 1
  have hnorm : ‖angularPoint 0 0 1‖^2 = 1 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, angularPoint]
  have hproj : Project (angularPoint 0 0 1) = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j
    unfold Project
    rw [Matrix.of_apply, hnorm]
    fin_cases i <;> fin_cases j <;> norm_num [kr, angularPoint]
  unfold axialOddHessian TTproject
  dsimp only
  rw [hproj]
  simp only [dot3, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.trace, Matrix.diag_apply]
  norm_num [screenMatrix, crossMatrix, angularPoint, h]
  ring

/-- The azimuthal average expressed in the same rotated screen
tensor as the momentum amplitude. -/
theorem oddQuadrupoleMixedEntry_screenAverage (Q : Mat3) (hQ : Q.IsSymm)
    (p q x y s : ℝ) (hn : x^2 + y^2 + s^2 = 1) :
    (oddQuadrupoleMixedEntry Q p q x y s +
      oddQuadrupoleMixedEntry Q p q (-y) x s +
      oddQuadrupoleMixedEntry Q p q (-x) (-y) s +
      oddQuadrupoleMixedEntry Q p q y (-x) s) / 4 =
    -(s * (1-s^2) / 2) * dot3 (screenMatrix p q) (axialOddHessian Q) := by
  rw [oddQuadrupoleMixedEntry_four_turns Q hQ, axialOddHessian_screenPair Q hQ,
    show x^2 + y^2 = 1 - s^2 by linarith]
  ring

end QG.Scalar.Laboratory
