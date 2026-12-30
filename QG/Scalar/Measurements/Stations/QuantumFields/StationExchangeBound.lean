import QG.Approximation.GramKernels.GaussianWeight

/-! The Gaussian deficit of an exchange is quadratic in the
antilinear part of the symplectic projection. -/

noncomputable section

open QG.Approximation
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- First component after exchanging the projected directions. -/
def stationExchangeEntry (p : E → E) (x y : E) := x - p x + p y

private theorem exchange_pair_im (p : E → E)
    (hp : ∀ x y, (⟪x - p x, p y⟫_ℂ).im = 0) (x y u v : E) :
    (⟪stationExchangeEntry p x y, stationExchangeEntry p u v⟫_ℂ).im =
      (⟪x - p x, u - p u⟫_ℂ).im + (⟪p y,p v⟫_ℂ).im := by
  have h : (⟪p y,u - p u⟫_ℂ).im = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (p y) (u - p u), Complex.conj_im, hp, neg_zero]
  simp only [stationExchangeEntry, inner_add_left, inner_add_right, Complex.add_im, hp,
    h, add_zero, zero_add]

private theorem exchange_self_im (p : E → E)
    (hp : ∀ x y, (⟪x - p x, p y⟫_ℂ).im = 0) (x : E) :
    (⟪x - p x, Complex.I • x - p (Complex.I • x)⟫_ℂ).im +
      (⟪p x,p (Complex.I • x)⟫_ℂ).im = ‖x‖ ^ 2 := by
  rw [← exchange_pair_im p hp x x (Complex.I • x) (Complex.I • x)]
  simp only [stationExchangeEntry, sub_add_cancel, inner_smul_right, Complex.I_mul_im,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re]

private theorem exchange_defect_sq (x y : E) :
    ‖y - Complex.I • x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x,y⟫_ℂ).im := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_smul_left, norm_smul, Complex.norm_I,
    one_mul, Complex.conj_I, neg_mul, RCLike.re_eq_complex_re, Complex.neg_re,
    Complex.I_mul_re, neg_neg]
  ring

private theorem exchange_defect_le (p : E → E) {d : ℝ}
    (h : ∀ x, ‖p (Complex.I • x) - Complex.I • p x‖ ≤ d * ‖x‖) (x y : E) :
    ‖stationExchangeEntry p (Complex.I • x) (Complex.I • y) -
      Complex.I • stationExchangeEntry p x y‖ ^ 2 ≤ 2 * d^2 * (‖x‖^2 + ‖y‖^2) := by
  have he : stationExchangeEntry p (Complex.I • x) (Complex.I • y) -
      Complex.I • stationExchangeEntry p x y =
      (p (Complex.I • y) - Complex.I • p y) - (p (Complex.I • x) - Complex.I • p x) := by
    simp only [stationExchangeEntry, smul_add, smul_sub]
    abel
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (h y) (h x))) 2).trans
  nlinarith only [sq_nonneg (d * ‖x‖ - d * ‖y‖)]

private theorem exchange_exp_pair {u v a : ℝ} (h : a ≤ (u + v) / 2) :
    2 * Real.exp a ≤ Real.exp u + Real.exp v := by
  have h₁ := Real.add_one_le_exp (u - a)
  have h₂ := Real.add_one_le_exp (v - a)
  have h₃ : 2 ≤ Real.exp (u - a) + Real.exp (v - a) := by linarith
  simpa only [add_mul, ← Real.exp_add, sub_add_cancel] using
    mul_le_mul_of_nonneg_right h₃ (Real.exp_pos a).le

/-- Pair a phase point with its quarter turn. The two linear terms
cancel by the symplectic identity on the two copies. -/
theorem stationExchangeBound (p : E → E)
    (hp : ∀ x y, (⟪x - p x, p y⟫_ℂ).im = 0) {d : ℝ}
    (h : ∀ x, ‖p (Complex.I • x) - Complex.I • p x‖ ≤ d * ‖x‖) (x y : E) :
    let q := fun u v => Real.exp (-(‖stationExchangeEntry p u v‖ ^ 2 +
      ‖stationExchangeEntry p v u‖ ^ 2) / 2)
    2 * Real.exp (-(1 + 2*d^2) * temp 1 * (2 * (‖x‖^2 + ‖y‖^2))) ≤
      q x y + q (Complex.I • x) (Complex.I • y) := by
  intro q
  have h₁ := exchange_defect_le p h x y
  have h₂ := exchange_defect_le p h y x
  rw [exchange_defect_sq, exchange_pair_im p hp] at h₁ h₂
  apply exchange_exp_pair
  unfold temp
  linarith only [h₁, h₂, exchange_self_im p hp x, exchange_self_im p hp y]

end QG.Scalar.Measurements.Stations
