import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleSlope

/-! The cubic scalar error obtained from a quadratic gradient error on a ray. -/

noncomputable section
open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

/-- The fitted scalar has a cubic error relative to its quadratic value
when the gradient has a uniform quadratic error along the opening. -/
theorem opening_high_scalar {b K C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) {p : Amp}
    (hp : Amplitude p) (hK : normAmp p ≤ K * b) {a : ℝ → ℝ} {g : ℝ → Amp}
    (hZero : a 0 = 0) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt a (2 * (pairAmp (g t) p).re) t ∧ Amplitude (g t) ∧
        normAmp (g t - t • p) ≤ C * b ^ 2) :
    |a 1 - normAmp p ^ 2| ≤ 2 * C * K * b ^ 3 := by
  let F (t : ℝ) := a t - t ^ 2 * normAmp p ^ 2
  have hSlope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt F d t ∧ ‖d‖ ≤ 2*C*K*b^3 := by
    obtain ⟨ha, hg, hError⟩ := h t ht
    have hSq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    refine ⟨_,ha.sub (hSq.mul_const (normAmp p ^ 2)),?_⟩
    rw [Real.norm_eq_abs]
    refine (opening_pair_error hp hg t).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hError hK (Real.sqrt_nonneg _) (mul_nonneg hC (pow_nonneg hb.le 2)))
      zero_le_two).trans_eq (by ring)
  choose _d hd hBound using hSlope
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv]; exact hBound t ht) (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa only [F, hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, zero_mul, one_mul,
    sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hMean

end QG.Scalar.Dynamics.Einstein
