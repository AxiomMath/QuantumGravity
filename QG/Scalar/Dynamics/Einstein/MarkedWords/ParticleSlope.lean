import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The particle slope obtained by rescaling a fitted opening ray. -/

noncomputable section
open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

/-- The slope error from a perturbed ray amplitude is bounded by the product
of its amplitude error and the norm of the ray direction. -/
theorem opening_pair_error {p q : Amp} (hp : Amplitude p) (hq : Amplitude q) (s : ℝ) :
    |2 * (pairAmp q p).re - 2 * s * normAmp p ^ 2| ≤
      2 * (normAmp (q - s • p) * normAmp p) := by
  have hs : Amplitude (s • p) := amplitude_smul (s : ℂ) hp
  have hPair : (pairAmp (q - s • p) p).re = (pairAmp q p).re - s * normAmp p ^ 2 := by
    rw [show s • p = (s : ℂ) • p from rfl,
      pair_sub_left hq (amplitude_smul (s : ℂ) hp) hp, Complex.sub_re,
      pair_smul_left, Complex.conj_ofReal, pair_norm_sq hp,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show 2 * (pairAmp q p).re - 2 * s * normAmp p ^ 2 =
    2 * (pairAmp (q - s • p) p).re by rw [hPair]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (pair_bound (amplitude_sub hq hs) hp)) (by norm_num)

/-- Along the opening interval, the rescaled derivative differs from
the particle slope by the gradient error and the squared-norm error. -/
theorem opening_particle_slope {b C η : ℝ} (hb : 0 < b) (hC : 0 ≤ C) {p : Amp}
    (hp : Amplitude p) (hK : normAmp p ≤ 2 * b) (hSq : |normAmp p ^ 2 - b ^ 2| ≤ η * b ^ 2)
    {a : ℝ → ℝ} {g : ℝ → Amp}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt a (2 * (pairAmp (g s) p).re) s ∧
      Amplitude (g s) ∧ normAmp (g s - s • p) ≤ C * b ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    ∃ d, HasDerivAt (fun r => a (r / b)) d t ∧ |d - 2 * t| ≤ 4 * C * b ^ 2 + 2 * η * b := by
  let s := t / b
  have hs : s ∈ Icc 0 1 := ⟨div_nonneg ht.1 hb.le, (div_le_one hb).mpr ht.2⟩
  obtain ⟨ha, hg, hError⟩ := h s hs
  let d := 2 * (pairAmp (g s) p).re / b
  refine ⟨d, ?_, ?_⟩
  · simpa only [Function.comp_def, div_eq_mul_inv, one_mul, d] using
      ha.comp t ((hasDerivAt_id' t).div_const b)
  · let e := 2 * (pairAmp (g s) p).re - 2 * s * normAmp p ^ 2
    have hErr : |e| ≤ 4 * C * b ^ 3 := by
      refine (opening_pair_error hp hg s).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hError hK (Real.sqrt_nonneg _) (mul_nonneg hC (sq_nonneg _)))
        (by norm_num)).trans_eq ?_
      ring
    have hSplit : d - 2 * t = e / b + (2 * s * (normAmp p ^ 2 - b ^ 2)) / b := by
      dsimp only [d, e, s]
      field_simp [hb.ne']
      ring
    have hFirst : |e / b| ≤ 4 * C * b ^ 2 := by
      rw [abs_div, abs_of_pos hb]
      exact (div_le_iff₀ hb).mpr (hErr.trans_eq (by ring))
    have hSecond : |(2 * s * (normAmp p ^ 2 - b ^ 2)) / b| ≤ 2 * η * b := by
      rw [abs_div, abs_of_pos hb, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hs.1)]
      apply (div_le_iff₀ hb).mpr
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 zero_le_two) hSq
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [hSplit]
    exact (abs_add_le _ _).trans (add_le_add hFirst hSecond)

end QG.Scalar.Dynamics.Einstein
