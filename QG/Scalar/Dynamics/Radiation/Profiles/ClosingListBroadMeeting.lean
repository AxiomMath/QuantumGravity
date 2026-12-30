import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy

/-! Selection and power bounds for the broad comparison meeting dyads. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH
open private exists_activation_upper_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy

set_option autoImplicit false

theorem broad_meeting_radii {c : Constants} {L d : ℕ → ℝ} {j : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) (hd : Tendsto d atTop atTop) {A : ℝ} (hA : 0 < A)
    (hUpper : ∀ᶠ n in atTop, d n ≤ A * L n)
    (hMeet : ∀ᶠ n in atTop, d n / 8 ≤ c.mass * r (j n) ∧ c.mass * r (j n) ≤ 8 * d n) :
    Tendsto j atTop atTop ∧ ∀ᶠ n in atTop,
      (r (j n))^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ) ∧
        (L n)^(44/100 : ℝ) ≤ L n * (r (j n))^(-(1/2) : ℝ) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  constructor
  · apply tendsto_atTop.2
    intro k
    filter_upwards [hd.eventually_gt_atTop (8 * (c.mass * r k)), hMeet] with n hn hnMeet
    by_contra! hIndex
    have hRadius : r (j n) ≤ r k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hIndex.le
    have hBound := hnMeet.1.trans (mul_le_mul_of_nonneg_left hRadius hMass.le)
    linarith only [hBound, hn]
  · let B := 8*A/c.mass
    have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp hL).eventually_ge_atTop B
    filter_upwards [hL.eventually_ge_atTop 1, hUpper, hMeet, hGrow] with n hn hnUpper hnMeet hnGrow
    let l := L n
    have hl : 0 < l := zero_lt_one.trans_le hn
    have hB : 0 < B := div_pos (mul_pos (by norm_num) hA) hMass
    have hScale : d n / A ≤ l := (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using hnUpper)
    have hRadius : r (j n) ≤ l^(11/10 : ℝ) := calc
      _ ≤ (8 * d n) / c.mass := (le_div_iff₀ hMass).mpr (by simpa only [mul_comm] using hnMeet.2)
      _ = B * (d n / A) := by dsimp only [B]; field_simp
      _ ≤ B * l := mul_le_mul_of_nonneg_left hScale hB.le
      _ ≤ l^(1/10 : ℝ) * l := mul_le_mul_of_nonneg_right hnGrow hl.le
      _ = _ := by
        nth_rw 2 [← Real.rpow_one l]
        rw [← Real.rpow_add hl]
        norm_num
    have hr : 0 < r (j n) := pow_pos (by norm_num) _
    constructor
    · calc
        _ ≤ (l^(11/10 : ℝ))^(2/3 : ℝ) := Real.rpow_le_rpow hr.le hRadius (by norm_num)
        _ = l^(11/15 : ℝ) := by rw [← Real.rpow_mul hl.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    · calc
        _ ≤ l^(45/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        _ = l * (l^(11/10 : ℝ))^(-(1/2) : ℝ) := by
          rw [← Real.rpow_mul hl.le]
          nth_rw 2 [← Real.rpow_one l]
          rw [← Real.rpow_add hl]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hr hRadius (by norm_num)) hl.le

theorem broad_meeting_exists (c : Constants) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    ∃ j : ℕ → ℕ, ∀ᶠ n in atTop,
      d n / 8 ≤ c.mass * r (j n) ∧ c.mass * r (j n) ≤ 8 * d n := by
  classical
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hChoice {x : ℝ} (hx : c.mass ≤ x) :
      ∃ j : ℕ, x / 8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8 * x := by
    obtain ⟨j, hlo, hhi⟩ := exists_activation_upper_dyad ((one_le_div hMass).mpr hx)
    rw [← mul_div_assoc, div_le_iff₀ hMass] at hlo
    rw [← mul_div_assoc, le_div_iff₀ hMass] at hhi
    exact ⟨j, by linarith only [hlo, hx, hMass], by linarith only [hhi]⟩
  let j (n : ℕ) : ℕ :=
    if hn : c.mass ≤ d n then (hChoice hn).choose else 0
  refine ⟨j, (hd.eventually_ge_atTop c.mass).mono fun n hn => ?_⟩
  simpa only [j, dite_eq_left hn] using (hChoice hn).choose_spec

end QG.Scalar.Dynamics.Radiation
