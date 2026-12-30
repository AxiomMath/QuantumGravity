import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A cofactor kernel vector on a prescribed column list. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Vanishing of the larger minors makes the signed minors a kernel vector.
The entry in the added column is the determinant of the original minor. -/
theorem stationCellCofactor {ρ ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : Matrix ρ ι ℝ) (r : Fin d → ρ) (c : Fin d → ι) (j : ι)
    (hj : j ∉ Set.range c)
    (h : ∀ (r' : Fin (d + 1) → ρ) (c' : Fin (d + 1) → ι),
      (A.submatrix r' c').det = 0) :
    let b : Fin (d + 1) → ι := Fin.cons j c
    let v : ι → ℝ := fun i => ∑ k : Fin (d + 1), if b k = i then
      (-1 : ℝ) ^ k.val * (A.submatrix r (b ∘ k.succAbove)).det else 0
    A.mulVec v = 0 ∧ v j = (A.submatrix r c).det := by
  intro b v
  constructor
  · funext x
    change (∑ i, A x i * ∑ k : Fin (d + 1), if b k = i then
      (-1 : ℝ) ^ k.val * (A.submatrix r (b ∘ k.succAbove)).det else 0) = 0
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    calc
      _ = (A.submatrix (Fin.cons x r) b).det := by
        rw [Matrix.det_succ_row_zero]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Matrix.submatrix_submatrix, Fin.cons_comp_succ, Matrix.submatrix_apply,
          Fin.cons_zero, mul_assoc]
        rw [mul_left_comm]
      _ = 0 := h (Fin.cons x r) b
  · change (∑ k : Fin (d + 1), if b k = j then
      (-1 : ℝ) ^ k.val * (A.submatrix r (b ∘ k.succAbove)).det else 0) = _
    have hNe (k : Fin d) : b k.succ ≠ j := by
      intro hk
      exact hj ⟨k, by simpa only [b, Fin.cons_succ] using hk⟩
    have hHead : b 0 = j := by simp only [b, Fin.cons_zero]
    have hTail : b ∘ Fin.succ = c := by simp only [b, Fin.cons_comp_succ]
    rw [Fin.sum_univ_succ]
    simp [hNe, hHead, hTail]

end QG.Scalar.Measurements.Stations
