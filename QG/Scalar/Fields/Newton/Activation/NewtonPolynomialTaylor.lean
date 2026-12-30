import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Taylor

/-! Uniform cubic Taylor estimates for the selected scalar polynomials. -/

noncomputable section

open Set
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Derivative bounds on the collar control the local remainder.
Farther spectral endpoints only need the uniform bound on values. -/
theorem newton_polynomial_taylor {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ (p : ℝ[X]) {C t : ℝ}, |t| ≤ d →
      (C ≤ d ∨ |t| ≤ d / 2) →
      (∀ s ∈ Icc (-C) C, |p.eval s| ≤ B) →
      (∀ i ≤ 4, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B) →
      ∃ u v : ℝ, |p.eval t| ≤ K ∧ |deriv p.eval t| ≤ K ∧ |u| ≤ K ∧ |v| ≤ K ∧
        ∀ s ∈ Icc (-C) C,
          |p.eval s - (p.eval t + deriv p.eval t * (s-t) + u * (s-t)^2 + v * (s-t)^3)| ≤
            K * |s-t|^4 := by
  let D : ℝ := max 1 (2 / d)
  let K : ℝ := max 1 (5 * B * D^4)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hBK : B ≤ K := calc
    _ ≤ 5 * B := by linarith
    _ ≤ 5 * B * D^4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)
    _ ≤ K := le_max_right _ _
  refine ⟨K, le_max_left _ _, ?_⟩
  intro p C t ht hHalf hValue hDeriv
  let u := iteratedDeriv 2 p.eval t / 2
  let v := iteratedDeriv 3 p.eval t / 6
  have htD : t ∈ Icc (-d) d := abs_le.mp ht
  have h₀ : |p.eval t| ≤ B := by simpa only [iteratedDeriv_zero] using hDeriv 0 (by decide) t htD
  have h₁ : |deriv p.eval t| ≤ B := by simpa only [iteratedDeriv_one] using hDeriv 1 (by decide) t htD
  have h₂ : |u| ≤ B := by
    dsimp only [u]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hDeriv 2 (by decide) t htD)
  have h₃ : |v| ≤ B := by
    dsimp only [v]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hDeriv 3 (by decide) t htD)
  refine ⟨u, v, h₀.trans hBK, h₁.trans hBK, h₂.trans hBK, h₃.trans hBK, ?_⟩
  intro s hs
  by_cases hsD : s ∈ Icc (-d) d
  · by_cases hts : t = s
    · subst s
      simp
    have hp : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
    have hp₄ : ContDiff ℝ 4 p.eval := hp.of_le (by simp)
    obtain ⟨z, hz, hRem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hts hp₄.contDiffOn
    have hzD : z ∈ Icc (-d) d := uIcc_subset_Icc htD hsD (uIoo_subset_uIcc_self hz)
    have hWithin (j : ℕ) :
        iteratedDerivWithin j p.eval (uIcc t s) t = iteratedDeriv j p.eval t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hts)
        (hp.contDiffAt.of_le (by simp)) left_mem_uIcc
    have hPoly : taylorWithinEval p.eval 3 (uIcc t s) t s =
        p.eval t + deriv p.eval t * (s-t) + u * (s-t)^2 + v * (s-t)^3 := by
      rw [taylorWithinEval_succ p.eval 2, taylorWithinEval_succ p.eval 1,
        taylorWithinEval_succ p.eval 0, taylor_within_zero_eval, hWithin 1, hWithin 2, hWithin 3]
      norm_num [iteratedDeriv_one, Nat.factorial, smul_eq_mul, u, v]
      ring
    rw [← hPoly, hRem, abs_div, abs_mul, abs_pow]
    norm_num [Nat.factorial]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ((hDeriv 4 le_rfl z hzD).trans hBK) (by positivity))
  · have hCd : ¬ C ≤ d := fun h => hsD ⟨(neg_le_neg h).trans hs.1, hs.2.trans h⟩
    have htSmall := hHalf.resolve_left hCd
    have hsLarge : d < |s| := lt_of_not_ge fun h => hsD (abs_le.mp h)
    have hTriangle := abs_add_le (s-t) t
    rw [sub_add_cancel] at hTriangle
    have hGap : d / 2 ≤ |s-t| := by linarith only [hsLarge, htSmall, hTriangle]
    have hScale : 1 ≤ D * |s-t| := calc
      _ = (2 / d) * (d / 2) := by field_simp
      _ ≤ D * |s-t| := mul_le_mul (le_max_right _ _) hGap (by positivity) hD₀
    let R := (D * |s-t|)^4
    have hR : 1 ≤ R := one_le_pow₀ hScale
    have hConst {x : ℝ} (hx : |x| ≤ B) : |x| ≤ B * R := hx.trans (le_mul_of_one_le_right hB hR)
    have hTerm {x : ℝ} (hx : |x| ≤ B) (j : ℕ) (hj : j ≤ 4) : |x * (s-t)^j| ≤ B * R := by
      rw [abs_mul, abs_pow]
      have hPower : |s-t|^j ≤ R :=
        (pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hD) j).trans
          (pow_le_pow_right₀ hScale hj)
      exact mul_le_mul hx hPower (pow_nonneg (abs_nonneg _) _) hB
    calc
      _ ≤ |p.eval s| + (|p.eval t| + |deriv p.eval t * (s-t)| + |u * (s-t)^2| + |v * (s-t)^3|) :=
        (abs_sub _ _).trans (add_le_add le_rfl
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)))
      _ ≤ B * R + (B * R + B * R + B * R + B * R) :=
        add_le_add (hConst (hValue s hs))
          (add_le_add (add_le_add (add_le_add (hConst h₀)
            (by simpa only [pow_one] using hTerm h₁ 1 (by decide)))
            (hTerm h₂ 2 (by decide))) (hTerm h₃ 3 (by decide)))
      _ = (5 * B * D^4) * |s-t|^4 := by dsimp only [R]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QG.Scalar.Fields
