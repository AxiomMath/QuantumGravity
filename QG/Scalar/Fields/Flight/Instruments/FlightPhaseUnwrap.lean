import QG.ScalarModel.Amplitudes

/-! A simultaneous interval test determines the phase slope to a given tolerance. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Comparisons with a uniformly positive real overlap bound the difference of phase slopes. -/
theorem flight_phase_unwrap {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a b : ℝ,
      (∀ s ∈ Icc (0:ℝ) 1, ∃ (z : ℂ) (p q : ℝ), m ≤ p ∧ 0 ≤ q ∧
        ‖cis (s*a) * z - (p:ℂ)‖ ≤ δ ∧ ‖cis (s*b) * z - (q:ℂ)‖ ≤ δ) →
      |a-b| ≤ ε := by
  let θ := min ε (Real.pi / 2)
  have hθ : 0 < θ := lt_min hε Real.pi_div_two_pos
  have hθπ : θ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hSinPos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  let δ := m * Real.sin θ / 3
  refine ⟨δ, div_pos (mul_pos hm hSinPos) (by norm_num), ?_⟩
  intro a b hFits
  by_contra! hDiff
  have hDiffPos : 0 < |a - b| := hε.trans hDiff
  let s := θ / |a - b|
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hθ hDiffPos).le, (div_le_one hDiffPos).2 ((min_le_left _ _).trans hDiff.le)⟩
  let t := s * (b - a)
  have ht : |t| = θ := by
    dsimp only [t]
    rw [abs_mul, abs_of_nonneg hs.1, abs_sub_comm b a]
    exact div_mul_cancel₀ θ hDiffPos.ne'
  have hSin : |Real.sin t| = Real.sin θ := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (ht.trans_le hθπ.le), ht]
  obtain ⟨z, p, q, hp, _, ha, hb⟩ := hFits s hs
  have hRotate : cis t * cis (s * a) = cis (s * b) := by
    simp only [cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    rw [show t + s * a = s * b by dsimp only [t]; ring]
  have hUnit : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hImag : (cis t * (p : ℂ) - (q : ℂ)).im = Real.sin t * p := by
    have hCisIm : (cis t).im = Real.sin t := by
      rw [cis, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, sub_zero, hCisIm]
  have hError : ‖cis t * (p : ℂ) - (q : ℂ)‖ ≤ δ + δ := calc
    _ = ‖cis t * ((p : ℂ) - cis (s * a) * z) + (cis (s * b) * z - (q : ℂ))‖ := by
      rw [mul_sub, ← mul_assoc, hRotate]
      ring_nf
    _ ≤ ‖cis t * ((p : ℂ) - cis (s * a) * z)‖ + ‖cis (s * b) * z - (q : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ δ + δ := by
      rw [norm_mul, hUnit, one_mul, norm_sub_rev]
      exact add_le_add ha hb
  have hBound : m * Real.sin θ ≤ δ + δ := calc
    _ ≤ p * Real.sin θ := mul_le_mul_of_nonneg_right hp hSinPos.le
    _ = |(cis t * (p : ℂ) - (q : ℂ)).im| := by
      rw [hImag, abs_mul, hSin, abs_of_nonneg (hm.le.trans hp), mul_comm]
    _ ≤ ‖cis t * (p : ℂ) - (q : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ δ + δ := hError
  dsimp only [δ] at hBound
  linarith only [hBound, mul_pos hm hSinPos]

end QG.Scalar.Fields
