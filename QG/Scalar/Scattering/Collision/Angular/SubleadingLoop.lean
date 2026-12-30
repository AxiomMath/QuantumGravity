import QG.ScalarModel.CollisionInput

/-! The scalar and tensor contributions to the imaginary part of the loop input. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel
open scoped Classical

def subleadingScalarSquare (r : ℝ) : ℝ :=
  (161 - 361 * r * (1-r)) / 30 + 4 * (Real.log r / r + Real.log (1-r) / (1-r))

def subleadingTensorSquare (r : ℝ) : ℝ :=
  (1 + 39 * r * (1-r)) / 15 + 4 * (r^3 * Real.log r + (1-r)^3 * Real.log (1-r))

/-- The imaginary part of the prescribed loop is independent of the
renormalization scale and of the real contact parameter. -/
theorem loopInput_im {ξ r μ : ℝ} (C : ℝ) (hξ : 0 < ξ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hμ : 0 < μ) :
    (loopInput ξ r μ C).im =
      Real.pi * ξ^2 * (subleadingScalarSquare r + subleadingTensorSquare r) := by
  have hy : 0 < 1-r := sub_pos.mpr hr.2
  have hrt : 0 < ξ*r := mul_pos hξ hr.1
  have hyt : 0 < ξ*(1-r) := mul_pos hξ hy
  have hn₁ : -ξ*r < 0 := by rw [neg_mul]; exact neg_neg_of_pos hrt
  have hn₂ : -ξ*(1-r) < 0 := by rw [neg_mul]; exact neg_neg_of_pos hyt
  have hμ2 : μ^2 ≠ 0 := pow_ne_zero _ hμ.ne'
  have hlog₁ : Real.log (ξ*r / μ^2) = Real.log (ξ / μ^2) + Real.log r := by
    rw [mul_div_right_comm, Real.log_mul (div_ne_zero hξ.ne' hμ2) hr.1.ne']
  have hlog₂ : Real.log (ξ*(1-r) / μ^2) = Real.log (ξ / μ^2) + Real.log (1-r) := by
    rw [mul_div_right_comm, Real.log_mul (div_ne_zero hξ.ne' hμ2) hy.ne']
  have i01 : (0 : Fin 3) + 1 = 1 := by decide
  have i02 : (0 : Fin 3) + 2 = 2 := by decide
  have i11 : (1 : Fin 3) + 1 = 2 := by decide
  have i12 : (1 : Fin 3) + 2 = 0 := by decide
  have i21 : (2 : Fin 3) + 1 = 0 := by decide
  have i22 : (2 : Fin 3) + 2 = 1 := by decide
  simp only [loopInput, Fin.sum_univ_three, i01, i02, i11, i12, i21, i22,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h10 : ¬ (1 : Fin 3) < 0 := by decide
  have h20 : ¬ (2 : Fin 3) < 0 := by decide
  have h21 : ¬ (2 : Fin 3) < 1 := by decide
  have haAbs₁ : |-ξ*r| = ξ*r := by rw [abs_of_neg hn₁, neg_mul, neg_neg]
  have haAbs₂ : |-ξ*(1-r)| = ξ*(1-r) := by rw [abs_of_neg hn₂, neg_mul, neg_neg]
  simp only [Matrix.tail_cons, Matrix.head_cons, ite_eq_left h01, ite_eq_left h02,
    ite_eq_left h12, ite_eq_right h10, ite_eq_right h20, ite_eq_right h21,
    ite_eq_right (lt_irrefl _), abs_of_pos hξ, haAbs₁, haAbs₂, hlog₁, hlog₂, zero_add, add_zero]
  simp only [hξ, hn₁.not_gt, hn₂.not_gt, ite_true, ite_false, sub_zero]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
    Complex.sub_re, Complex.add_re, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, pow_two,
    mul_zero, zero_mul, sub_zero, add_zero, zero_sub, one_mul]
  norm_num
  unfold subleadingScalarSquare subleadingTensorSquare
  field_simp [hξ.ne', hr.1.ne', hy.ne']
  ring

end QG.Scalar.Scattering
