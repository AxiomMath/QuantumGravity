import QG.Approximation.GramKernels.WeakShift

/-! Solve the vacuum matrix element from its radial derivative, including the zero-dimensional case. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


theorem radial_scalar {f : ℝ → ℂ} {z : ℂ}
    (hf : ∀ r : ℝ, HasDerivAt f (2 * (r:ℂ) * z * f r) r) :
    f 1 = Complex.exp z * f 0 := by
  let g (r : ℝ) := Complex.exp (-z * (r:ℂ)^2) * f r
  have hd (r : ℝ) : HasDerivAt g 0 r := by
    have he := (((hasDerivAt_id' r).ofReal_comp.pow 2).const_mul (-z)).cexp
    refine (he.mul (hf r)).congr_deriv ?_
    push_cast
    ring
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 1 0
  simp only [g,Complex.ofReal_one,Complex.ofReal_zero,one_pow,mul_one,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Complex.exp_zero,one_mul] at he
  rw [← he,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

theorem radial_equation {h : ℝ} (hh : 0 < h) {r a : ℝ} {x y : ℂ}
    (he : (h:ℂ) * (x + Complex.I * (-Complex.I * x)) =
      -((0:ℂ) + Complex.I * ↑(-(r*a))) * y) :
    Complex.I * x = 2 * (r:ℂ) * (-(temp h : ℂ) * ↑a) * y := by
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  have hp : 2 * (h:ℂ) * x = Complex.I * r * a * y := by
    push_cast at he
    linear_combination he + (h:ℂ) * x * Complex.I_sq
  unfold temp
  push_cast
  field_simp
  linear_combination 2 * Complex.I * hp + 2 * (r:ℂ) * a * y * Complex.I_sq

end QG.Approximation
