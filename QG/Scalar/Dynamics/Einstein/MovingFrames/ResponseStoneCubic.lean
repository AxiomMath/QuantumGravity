import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Cubic Hilbert-norm remainders for the linear and quadratic Stone lines. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open private stone_zero from QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

set_option autoImplicit false

/-- Three successive generator graphs give a quadratic approximation with
a cubic remainder at either sign of Stone time. -/
theorem response_stone_cubic {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {v y z w : H.E} (hy : Graph G.operator v y)
    (hz : Graph G.operator y z) (hw : Graph G.operator z w) (b : ℝ) :
    ‖U b v - v - b • (Complex.I • y) - (b^2/2 : ℝ) • (Complex.I^2 • z)‖ ≤
      ‖w‖ * |b|^3 := by
  let F (s : ℝ) := U s v - v - s • (Complex.I • y) - (s^2/2 : ℝ) • (Complex.I^2 • z)
  let D (s : ℝ) := Complex.I • (U s y - y - ((s : ℂ) * Complex.I) • z)
  have hDerivative (s : ℝ) : HasDerivAt F (D s) s := by
    have hQuad : HasDerivAt (fun r : ℝ => (r^2/2 : ℝ) • (Complex.I^2 • z))
        (s • (Complex.I^2 • z)) s := by
      convert ((hasDerivAt_pow 2 s).div_const 2).smul_const (Complex.I^2 • z) using 1
      congr 1
      ring
    have hCoeff : s • (Complex.I^2 • z) = Complex.I • (((s : ℂ) * Complex.I) • z) := by
      rw [← Complex.coe_smul, smul_smul, smul_smul, pow_two]
      congr 1
      ring
    have hRaw := (((stoneAlong hU hy s).2.sub_const v).sub
      ((hasDerivAt_id s).smul_const (Complex.I • y))).sub hQuad
    simpa only [F, D, id_eq, one_smul, Pi.sub_def, smul_sub, hCoeff] using hRaw
  have hDerivBound (s : ℝ) (hs : s ∈ uIcc 0 b) : ‖D s‖ ≤ b^2 / 2 * ‖w‖ := by
    have hAbs : |s| ≤ |b| := by
      simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
    have hSq : s^2 ≤ b^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    change ‖Complex.I • (U s y - y - ((s : ℂ) * Complex.I) • z)‖ ≤ _
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (rareReturn_stone_taylor hU hz hw s).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hSq (by norm_num)) (norm_nonneg _))
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hDerivative s).hasDerivWithinAt) hDerivBound left_mem_uIcc right_mem_uIcc
  have hZero : F 0 = 0 := by simp [F, stone_zero hU]
  simp only [hZero, sub_zero, Real.norm_eq_abs] at hMean
  refine hMean.trans ?_
  calc
    b^2/2 * ‖w‖ * |b| = (‖w‖ * |b|^3)/2 := by rw [← sq_abs b]; ring
    _ ≤ _ := div_le_self (by positivity) (by norm_num)

/-- The linear and quadratic time changes have the coefficients used in
the scale jets, with the same cubic order of error on the unit interval. -/
theorem response_stone_lines_cubic {H : Hilbert} {G : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone G U) {v y z w : H.E}
    (hy : Graph G.operator v y) (hz : Graph G.operator y z) (hw : Graph G.operator z w)
    (τ : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    let a := (τ : ℂ) * Complex.I
    ‖U (τ*t) v - v - t • (a • y) - (t^2/2 : ℝ) • (a^2 • z)‖ ≤
      |τ|^3 * ‖w‖ * |t|^3 ∧
    ‖U (τ*(t^2/2)) v - v - (t^2/2 : ℝ) • (a • y)‖ ≤ |τ|^2 * ‖z‖ * |t|^3 := by
  intro a
  have hFirst (r : ℝ) : (τ*r) • (Complex.I • y) = r • (a • y) := by
    simp only [a, ← Complex.coe_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    ring
  constructor
  · have hSecond : ((τ*t)^2/2 : ℝ) • (Complex.I^2 • z) = (t^2/2 : ℝ) • (a^2 • z) := by
      simp only [a, ← Complex.coe_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow]
      congr 1
      ring
    calc
      _ ≤ ‖w‖ * |τ*t|^3 := by
        rw [← hFirst, ← hSecond]
        exact response_stone_cubic hU hy hz hw (τ*t)
      _ = _ := by rw [abs_mul, mul_pow]; ring
  · have hBound := rareReturn_stone_taylor hU hy hz (τ*(t^2/2))
    rw [← smul_smul, Complex.coe_smul, hFirst] at hBound
    have hFourth : |t|^4 ≤ |t|^3 := by
      rw [pow_succ |t| 3]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) ht
    calc
      _ ≤ (τ*(t^2/2))^2 / 2 * ‖z‖ := hBound
      _ = |τ|^2 * ‖z‖ * (|t|^4/8) := by rw [mul_pow, ← sq_abs τ, ← sq_abs t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_self (pow_nonneg (abs_nonneg _) _) (by norm_num)).trans hFourth) (by positivity)

end QG.Scalar.Fields
