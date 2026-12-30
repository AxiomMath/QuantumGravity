import QG.ScalarModel.NullProfiles

/-! A common decay estimate from the value and angular bounds on the time average. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Null

set_option autoImplicit false

theorem stationWaveAverageScale {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K ≥ (0:ℝ), ∀ {R M x : ℝ}, 1 ≤ R → 0 ≤ M → 0 ≤ x →
    ∀ m : ModeIndex, x ≤ C * (M/R^15) →
    (angular m)^8 * x ≤ D * (R^16 * (M/R^15)) →
    x ≤ K * M / (R+(m.degree:ℝ))^15 := by
  refine ⟨2 ^ 15 * (C + D), by positivity, ?_⟩
  intro R M x hR hM hx m hValue hDerivative
  let d : ℝ := m.degree
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hSum : 0 < R + d := add_pos_of_pos_of_nonneg hRpos hd
  have hRescale {s : ℝ} (hs : 0 < s) (hScale : R + d ≤ 2 * s)
      (hBound : x ≤ (C + D) * M / s ^ 15) :
      x ≤ (2 ^ 15 * (C + D)) * M / (R + d) ^ 15 := by
    calc
      _ ≤ (C + D) * M / s ^ 15 := hBound
      _ = (2 ^ 15 * (C + D)) * M / (2 * s) ^ 15 := by
        rw [mul_pow]
        field_simp [hs.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hSum 15)
        (pow_le_pow_left₀ hSum.le hScale 15)
  by_cases hLow : d ≤ R
  · refine hRescale hRpos (by linarith) ?_
    rw [mul_div_assoc]
    exact hValue.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
      (div_nonneg hM (pow_nonneg hRpos.le 15)))
  · have hHigh : R < d := lt_of_not_ge hLow
    have hdpos : 0 < d := hRpos.trans hHigh
    refine hRescale hdpos (by linarith) ?_
    have hDegree : d ^ 2 ≤ angular m := by
      change d ^ 2 ≤ d * (d + 1)
      nlinarith only [hd]
    have hPower : d ^ 15 * R ≤ (angular m) ^ 8 := by
      calc
        _ ≤ d ^ 15 * d := mul_le_mul_of_nonneg_left hHigh.le (pow_nonneg hd 15)
        _ = (d ^ 2) ^ 8 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg d) hDegree 8
    have hRadial : R ^ 16 * (M / R ^ 15) = M * R := by
      calc
        _ = (M * R) * (R ^ 15 / R ^ 15) := by rw [pow_succ R 15]; ring
        _ = _ := by rw [div_self (pow_ne_zero 15 hRpos.ne'), mul_one]
    apply (le_div_iff₀ (pow_pos hdpos 15)).2
    apply (mul_le_mul_iff_of_pos_right hRpos).mp
    calc
      (x * d ^ 15) * R = (d ^ 15 * R) * x := by ring
      _ ≤ (angular m)^8 * x := mul_le_mul_of_nonneg_right hPower hx
      _ ≤ D * (M * R) := hRadial ▸ hDerivative
      _ = (D * M) * R := (mul_assoc ..).symm
      _ ≤ ((C + D) * M) * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hM) hRpos.le

end QG.Scalar.Measurements.Stations
