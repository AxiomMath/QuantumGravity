import QG.Scalar.Fields.Transfers.MovingSpectralTaylor

/-! The normalized integral remainder, including the centered value. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval

namespace QG.Scalar.Fields

/-- The Taylor remainder divided by the cube of the displacement, written
as a fixed-interval integral valid even at the center. -/
theorem moving_gate_taylor_integral {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ)
    (a t : ℝ) :
    χ t - (χ a + deriv χ a * (t-a) + (iteratedDeriv 2 χ a / 2) * (t-a)^2) =
      (t-a)^3 * ∫ s in (0 : ℝ)..1,
        ((1-s)^2 / 2) * iteratedDeriv 3 χ (a + s*(t-a)) := by
  let d := t-a
  let g (s : ℝ) := χ (a+s*d)
  have hg : ContDiff ℝ 3 g := hχ.comp (by fun_prop)
  have hg' (n : ℕ) (hn : n ≤ 3) :
      iteratedDeriv n g = fun s => d^n * iteratedDeriv n χ (a+s*d) := by
    have he : g = fun s => (fun u => χ (a+u)) (d*s) := by funext s; simp [g, mul_comm]
    have hc : ContDiff ℝ n (fun u => χ (a+u)) :=
      (hχ.of_le (by exact_mod_cast hn)).comp (contDiff_const.add contDiff_id)
    rw [he, iteratedDeriv_comp_const_mul hc d, iteratedDeriv_comp_const_add n χ a]
    simp only [mul_comm d]
  have hwithin (n : ℕ) (hn : n ≤ 3) {s : ℝ} (hs : s ∈ [[(0 : ℝ), 1]]) :
      iteratedDerivWithin n g [[(0 : ℝ), 1]] s = iteratedDeriv n g s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num : (0:ℝ) ≠ 1))
      (hg.contDiffAt.of_le (by exact_mod_cast hn)) hs
  have hpoly : taylorWithinEval g 2 [[(0 : ℝ), 1]] 0 1 =
      χ a + deriv χ a * d + (iteratedDeriv 2 χ a / 2) * d^2 := by
    rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval,
      hwithin 1 (by decide) left_mem_uIcc, hwithin 2 (by decide) left_mem_uIcc,
      hg' 1 (by decide), hg' 2 (by decide)]
    simp only [g, zero_mul, add_zero, pow_one, iteratedDeriv_one, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, Nat.cast_zero, one_mul, sub_zero, one_pow, smul_eq_mul]
    ring
  have h := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := 1) (n := 2) hg.contDiffOn
  rw [hpoly] at h
  have hg1 : g 1 = χ t := by dsimp [g, d]; congr 1; ring
  rw [hg1] at h
  change _ = d^3 * _
  rw [h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [hwithin 3 (by decide) hs, hg' 3 (by decide)]
  norm_num [Nat.factorial, smul_eq_mul]
  ring

end QG.Scalar.Fields
