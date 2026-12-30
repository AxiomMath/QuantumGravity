import Mathlib.Analysis.Matrix.PosDef

/-! Real frequency blocks of a skew-symmetric azimuthal generator. -/

noncomputable section

open Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- An orthogonal row basis diagonalizes the square and preserves the generator
within each nonnegative frequency block. -/
theorem stationAzimuth_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = -M) :
    ∃ (R : Matrix ι ι ℝ) (w : ι → ℝ), R * Rᵀ = 1 ∧ Rᵀ * R = 1 ∧
      (∀ i, 0 ≤ w i) ∧ (R * M * M = Matrix.diagonal (fun i => -(w i)^2) * R) ∧
      ∀ i j, w i ≠ w j → (R * M * Rᵀ) i j = 0 := by
  let G := Mᴴ * M
  have hG : G.IsHermitian := isHermitian_conjTranspose_mul_self M
  let Q : Matrix ι ι ℝ := hG.eigenvectorUnitary
  let R := Qᵀ
  let e := hG.eigenvalues
  let w : ι → ℝ := fun i => Real.sqrt (e i)
  let D := diagonal (-e)
  have hRR' : R * Rᵀ = 1 := by
    simpa only [R, Q, transpose_transpose, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hR'R : Rᵀ * R = 1 := by
    simpa only [R, Q, transpose_transpose, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hDiag : R * G * Rᵀ = diagonal e := by
    simpa only [R, Q, e, transpose_transpose, Unitary.conjStarAlgAut_star_apply,
      Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using
      hG.conjStarAlgAut_star_eigenvectorUnitary
  have hSquareConj : R * (M * M) * Rᵀ = D := by
    calc
      R * (M * M) * Rᵀ = -(R * G * Rᵀ) := by
        simp only [G, conjTranspose_eq_transpose_of_trivial, hM, neg_mul, mul_neg, neg_neg]
      _ = D := by
        rw [hDiag]
        exact diagonal_neg e
  have hSquare : R * M * M = D * R := by
    calc
      R * M * M = (R * (M * M) * Rᵀ) * R := by
        rw [mul_assoc _ Rᵀ R, hR'R, mul_one, mul_assoc]
      _ = D * R := by rw [hSquareConj]
  refine ⟨R, w, hRR', hR'R, fun i => Real.sqrt_nonneg (e i), ?_, ?_⟩
  · have hFreq : (fun i => -(w i)^2) = -e := by
      funext i
      exact congrArg Neg.neg (Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg M i))
    simpa only [hFreq] using hSquare
  intro i j hij
  let A := R * M * Rᵀ
  have hAA : A * A = D := by
    calc
      A * A = R * M * (Rᵀ * R) * M * Rᵀ := by simp only [A, mul_assoc]
      _ = D := by rw [hR'R, mul_one, hSquare, mul_assoc, hRR', mul_one]
  have hComm : A * D = D * A := calc
    A * D = A * (A * A) := congrArg (A * ·) hAA.symm
    _ = (A * A) * A := (mul_assoc A A A).symm
    _ = D * A := congrArg (· * A) hAA
  have hEntry := congrArg (fun B : Matrix ι ι ℝ => B i j) hComm
  change (A * diagonal (-e)) i j = (diagonal (-e) * A) i j at hEntry
  simp only [mul_diagonal, diagonal_mul, Pi.neg_apply] at hEntry
  have he : e i ≠ e j := fun h => hij (congrArg Real.sqrt h)
  have hProd : A i j * (-e j - -e i) = 0 := by linear_combination hEntry
  have hNe : -e j - -e i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact he (by simpa only [neg_neg] using congrArg Neg.neg h.symm)
  exact (mul_eq_zero.mp hProd).resolve_right hNe

end QG.Scalar.Measurements.Stations
