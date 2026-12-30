import QG.Scalar.Fields.Newton.Activation.NewtonStageBounds

/-! The remainder rate for the ordered middle-range comparison. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- The measured error and its amplification by the slack slope fit the
middle-range rate uniformly under the stage and shell bounds. -/
theorem newton_middle_rate {A B K C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ) (r b N : ℝ),
      0 < r → L ≤ A * r → r ≤ B * L → Real.exp ((j : ℝ) ^ 4) ≤ r →
      0 < b → b ≤ (j : ℝ) ^ 18 → 0 ≤ N → N ≤ L ^ (1 / 1024 : ℝ) →
      let h := trialOrderedHeight b
      1 ≤ h ∧ K * h * (1 + N) / r ≤ L ^ (-1 + 5 / 4096 : ℝ) ∧
        5 * C * ((6 + D * h * 11) * L ^ (-1 + 5 / 4096 : ℝ)) ≤ L ^ (-1 + 1 / 512 : ℝ) := by
  let fixed := max (2 * A * K) (5 * C * (6 + D * 11))
  have hPower := tendsto_rpow_atTop (by norm_num : 0 < (1 / 8192 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_height_subpower hB (by norm_num : 0 < (1 / 8192 : ℝ)),
    hPower.eventually_ge_atTop fixed] with L hL hHeight hFixed
  intro j r b N hr hAr hrB hj hb hbStage hN hNBound
  let p := L ^ (1 / 8192 : ℝ)
  let h := trialOrderedHeight b
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hp : 1 ≤ p := Real.one_le_rpow hL (by norm_num)
  have hCoefficient : 2 * A * K ≤ p := (le_max_left _ _).trans hFixed
  have hAmplifier : 5 * C * (6 + D * 11) ≤ p := (le_max_right _ _).trans hFixed
  obtain ⟨hh, hHeightBound⟩ := hHeight j (hj.trans hrB) b hb hbStage
  have hInverse : r⁻¹ ≤ A * L⁻¹ := calc
    _ ≤ (L / A)⁻¹ := inv_anti₀ (div_pos hLpos hA) ((div_le_iff₀ hA).mpr (by simpa [mul_comm] using hAr))
    _ = _ := by rw [inv_div, div_eq_mul_inv]
  have hMoment : 1 + N ≤ 2 * L ^ (1 / 1024 : ℝ) := by
    rw [two_mul]
    exact add_le_add (Real.one_le_rpow hL (by norm_num)) hNBound
  have hMeasured : K * h * (1 + N) / r ≤ L ^ (-1 + 5 / 4096 : ℝ) := calc
    _ = K * h * (1 + N) * r⁻¹ := div_eq_mul_inv _ _
    _ ≤ K * p * (2 * L ^ (1 / 1024 : ℝ)) * (A * L⁻¹) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hHeightBound hK) hMoment
        (by positivity) (by positivity)) hInverse (by positivity) (by positivity)
    _ = (2 * A * K) * (p * L ^ (1 / 1024 : ℝ) * L⁻¹) := by ring
    _ ≤ p * (p * L ^ (1 / 1024 : ℝ) * L⁻¹) :=
      mul_le_mul_of_nonneg_right hCoefficient (by positivity)
    _ = _ := by
      dsimp only [p]
      simp only [← Real.rpow_neg_one, ← Real.rpow_add hLpos]
      norm_num
  have hDnonneg : 0 ≤ D := zero_le_one.trans hD
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hSlack : 6 + D * h * 11 ≤ (6 + D * 11) * p := calc
    _ = 6 + (D * 11) * h := by ring
    _ ≤ 6 * p + (D * 11) * p := add_le_add (le_mul_of_one_le_right (by norm_num) hp)
      (mul_le_mul_of_nonneg_left hHeightBound (by positivity))
    _ = _ := by ring
  refine ⟨hh, hMeasured, ?_⟩
  change 5 * C * ((6 + D * h * 11) * L ^ (-1 + 5 / 4096 : ℝ)) ≤ _
  calc
    _ ≤ 5 * C * (((6 + D * 11) * p) * L ^ (-1 + 5 / 4096 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSlack (by positivity)) (by positivity)
    _ = (5 * C * (6 + D * 11)) * (p * L ^ (-1 + 5 / 4096 : ℝ)) := by ring
    _ ≤ p * (p * L ^ (-1 + 5 / 4096 : ℝ)) :=
      mul_le_mul_of_nonneg_right hAmplifier (by positivity)
    _ = L ^ (-1 + 3 / 2048 : ℝ) := by
      dsimp only [p]
      simp only [← Real.rpow_add hLpos]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

end QG.Scalar.Fields
