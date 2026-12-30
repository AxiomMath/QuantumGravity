import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius

/-! Power bounds above the physical opening radius. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel

set_option autoImplicit false

/-- Above the installed opening radius, the squared strength clears both
power floors and the rescaled cost satisfies the required power bound. -/
theorem opening_floor_prices (W : Canonical.RadialDelay.Windows) {ρ : ℝ} (hρ : 0 < ρ)
    {L C : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hC : subpower atTop L C 0) :
    ∀ᶠ n in atTop, ∀ {b : ℝ}, openingRadius W ρ (L n) < b →
      (L n)^(-1/16:ℝ) ≤ b^2/2 ∧ (L n)^(-1/10000:ℝ) ≤ (b/2)^2 ∧
        2/b*C n ≤ (L n)^(1/10000:ℝ) := by
  have hε : 0 < (1/40000:ℝ) := by norm_num
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ),
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop (2 : ℝ),
    opening_radius_slow W hρ hL _ hε, hC _ hε] with n hLn hTwo hRadius hCost
  intro b hAbove
  have hLn₀ := zero_lt_one.trans_le hLn
  have hRadius₀ := opening_radius_pos W hρ (L n)
  have hb := hRadius₀.trans hAbove
  rw [abs_of_pos (inv_pos.mpr hRadius₀), zero_add] at hRadius
  rw [zero_add] at hCost
  have hInv : b⁻¹ ≤ (L n)^(1/40000:ℝ) := (inv_anti₀ hRadius₀ hAbove.le).trans hRadius
  have hLower : (L n)^(-1/40000:ℝ) ≤ b := by
    rw [show (-1/40000:ℝ) = -(1/40000) by ring, Real.rpow_neg hLn₀.le]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hb) hInv
  have hHalf : (L n)^(-1/20000:ℝ) ≤ b/2 := by
    apply (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    calc
      _ ≤ (L n)^(1/40000:ℝ) * (L n)^(-1/20000:ℝ) :=
        mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hLn₀.le _)
      _ = (L n)^(-1/40000:ℝ) := by rw [← Real.rpow_add hLn₀]; norm_num
      _ ≤ b := hLower
  have hHalfSq : (L n)^(-1/10000:ℝ) ≤ (b/2)^2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hLn₀.le _) hHalf 2
    rwa [← Real.rpow_mul_natCast hLn₀.le, show (-1/20000:ℝ) * (2:ℕ) = -1/10000 by norm_num] at h
  refine ⟨?_, hHalfSq, ?_⟩
  · calc
      _ ≤ (L n)^(-1/10000:ℝ) := Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)
      _ ≤ (b/2)^2 := hHalfSq
      _ ≤ _ := by nlinarith only [sq_nonneg b]
  · rw [div_eq_mul_inv]
    calc
      _ ≤ 2 * b⁻¹ * (L n)^(1/40000:ℝ) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCost) (by positivity)
      _ ≤ (L n)^(1/40000:ℝ) * (L n)^(1/40000:ℝ) * (L n)^(1/40000:ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hTwo hInv (inv_pos.mpr hb).le (Real.rpow_nonneg hLn₀.le _))
          (Real.rpow_nonneg hLn₀.le _)
      _ = (L n)^(3/40000:ℝ) := by rw [← Real.rpow_add hLn₀, ← Real.rpow_add hLn₀]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLn (by norm_num)

end QG.Scalar.Dynamics.Einstein
