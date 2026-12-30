import QG.ScalarModel.Processes

/-! The subpower spectral threshold and its error on the broad strength range. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- One cutoff grows beyond the slope and inverse-strength scales while
remaining below the upper end of the broad low band. -/
theorem response_broad_window {L C W : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hC : subpower atTop L C 0) (hW : subpower atTop L W 0) :
    ∃ B : ℕ → ℝ, Tendsto B atTop atTop ∧ subpower atTop L B 0 ∧
      ∀ᶠ n in atTop, 1 ≤ B n ∧ B n ≤ (L n) ^ (2/3 : ℝ) ∧
        C n ≤ Real.sqrt (B n) ∧ W n ≤ Real.sqrt (B n) := by
  let B (n : ℕ) := max 1 (max (Real.log (L n)) (max ((C n)^2) ((W n)^2)))
  have hB₁ (n : ℕ) : 1 ≤ B n := le_max_left _ _
  have hBSquareC (n : ℕ) : (C n)^2 ≤ B n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBSquareW (n : ℕ) : (W n)^2 ≤ B n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTop : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_left _ _).trans (le_max_right _ _))
      (Real.tendsto_log_atTop.comp hL)
  have hB : subpower atTop L B 0 := by
    intro ε hε
    have hLog : ∀ᶠ t : ℝ in atTop, |Real.log t| ≤ |t^ε| := by
      simpa only [Real.norm_eq_abs, one_mul] using
        (isLittleO_log_rpow_atTop hε).def (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually hLog,
      hC (ε/2) (half_pos hε), hW (ε/2) (half_pos hε)] with n hn hLogN hCN hWN
    have hL₀ := zero_le_one.trans hn
    rw [abs_of_nonneg (zero_le_one.trans (hB₁ n)), zero_add]
    rw [abs_of_nonneg (Real.rpow_nonneg hL₀ _)] at hLogN
    have hSq {x : ℝ} (hx : |x| ≤ (L n)^(0+ε/2)) : x^2 ≤ (L n)^ε := by
      rw [zero_add] at hx
      calc
        x^2 = |x|^2 := (sq_abs x).symm
        _ ≤ ((L n)^(ε/2 : ℝ))^2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = (L n)^ε := by
          rw [← Real.rpow_mul_natCast hL₀]
          congr 1
          push_cast
          ring
    exact max_le (Real.one_le_rpow hn hε.le)
      (max_le ((le_abs_self _).trans hLogN) (max_le (hSq hCN) (hSq hWN)))
  refine ⟨B, hTop, hB, ?_⟩
  filter_upwards [hB (2/3) (by norm_num)] with n hn
  refine ⟨hB₁ n, ?_, ?_, ?_⟩
  · exact (le_abs_self _).trans (by simpa only [zero_add] using hn)
  · exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (hBSquareC n)))
  · exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (hBSquareW n)))

/-- The broad-band comparison cost tends to zero for any subpower cutoff
and multiplier, uniformly in their signs. -/
theorem response_broad_cost {L B M : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hB : subpower atTop L B 0) (hM : subpower atTop L M 0) :
    Tendsto (fun n => 3 * B n * (M n / L n)) atTop (𝓝 0) := by
  have hDecay : Tendsto (fun n => 3 * (L n) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL).const_mul 3
  apply squeeze_zero_norm' ?_ hDecay
  filter_upwards [hL.eventually_gt_atTop (0 : ℝ), hB (1/4) (by norm_num),
    hM (1/4) (by norm_num)] with n hLn hBn hMn
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hLn,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  rw [zero_add] at hBn hMn
  calc
    _ ≤ 3 * (L n)^(1/4 : ℝ) * ((L n)^(1/4 : ℝ) / L n) := by gcongr
    _ = 3 * (((L n)^(1/4 : ℝ) * (L n)^(1/4 : ℝ)) / L n) := by ring
    _ = 3 * (L n)^(-(1/2) : ℝ) := by
      rw [← Real.rpow_add hLn, ← Real.rpow_sub_one hLn.ne']
      norm_num

end QG.Scalar.Fields
