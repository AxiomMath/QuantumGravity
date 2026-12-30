import QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-! The value and angular derivative estimates give a common moment bound. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null
open private stationChangeCost_angular from QG.Scalar.Measurements.Stations.Variation.StationChangeCost

set_option autoImplicit false

theorem stationWaveMomentScale (c : Constants) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ K ≥ (0:ℝ), ∀ {R M x : ℝ}, 1 ≤ R → 0 ≤ M → 0 ≤ x →
    ∀ m : ModeIndex, m.type = .odd →
    x ≤ C * angular m * (M/R^15) →
    (angular m)^7 * x ≤ D * (M*R) →
    |Real.sqrt (angular m/(angular m-2)) / Real.sqrt (c.gamma*c.hbar) / angular m| * x ≤
      K / (R+(m.degree:ℝ))^15 * M := by
  let A := 2 / Real.sqrt (c.gamma * c.hbar)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨2 ^ 15 * (A * (C + D)), by positivity, ?_⟩
  intro R M x hR hM hx m hm hValue hDerivative
  let a := angular m
  let d : ℝ := m.degree
  have ha6 : 6 ≤ a := stationChangeCost_angular hm
  have ha : 0 < a := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hRpos : 0 < R := by linarith
  have hSum : 0 < R + d := add_pos_of_pos_of_nonneg hRpos hd
  have hSqrt : Real.sqrt (a / (a - 2)) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ ha2).mpr ?_⟩
    linarith
  change |Real.sqrt (a / (a - 2)) / Real.sqrt (c.gamma * c.hbar) / a| * x ≤ _
  have hNormalized :
      |Real.sqrt (a / (a - 2)) / Real.sqrt (c.gamma * c.hbar) / a| * x ≤ A * (x / a) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = (Real.sqrt (a / (a - 2)) / Real.sqrt (c.gamma * c.hbar)) * (x / a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hSqrt (Real.sqrt_nonneg _)) (div_nonneg hx ha.le)
  have hRescale {s : ℝ} (hs : 0 < s) (hScale : R + d ≤ 2 * s)
      (hBound : x / a ≤ (C + D) * M / s ^ 15) :
      A * (x / a) ≤ (2 ^ 15 * (A * (C + D))) / (R + d) ^ 15 * M := by
    calc
      _ ≤ A * ((C + D) * M / s ^ 15) := mul_le_mul_of_nonneg_left hBound hA
      _ = (2 ^ 15 * (A * (C + D))) / (2 * s) ^ 15 * M := by
        rw [mul_pow]
        field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hSum 15)
          (pow_le_pow_left₀ hSum.le hScale 15)) hM
  apply hNormalized.trans
  by_cases hLow : d ≤ R
  · refine hRescale hRpos (by linarith) ?_
    have hLowBound : x / a ≤ C * (M / R ^ 15) := by
      apply (div_le_iff₀ ha).2
      calc
        x ≤ C * a * (M / R ^ 15) := hValue
        _ = (C * (M / R ^ 15)) * a := by ring
    rw [mul_div_assoc]
    exact hLowBound.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD) (div_nonneg hM (pow_nonneg hRpos.le 15)))
  · have hHigh : R < d := lt_of_not_ge hLow
    have hdpos : 0 < d := hRpos.trans hHigh
    refine hRescale hdpos (by linarith) ?_
    have hDegree : d ^ 2 ≤ a := by
      change d ^ 2 ≤ d * (d + 1)
      nlinarith only [hd]
    have hPower : d ^ 15 * R ≤ a ^ 8 := by
      calc
        _ ≤ d ^ 15 * d := mul_le_mul_of_nonneg_left hHigh.le (pow_nonneg hd 15)
        _ = (d ^ 2) ^ 8 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg d) hDegree 8
    apply (le_div_iff₀ (pow_pos hdpos 15)).2
    apply (mul_le_mul_iff_of_pos_right hRpos).mp
    calc
      (x / a * d ^ 15) * R = (x / a) * (d ^ 15 * R) := mul_assoc ..
      _ ≤ (x / a) * a ^ 8 := mul_le_mul_of_nonneg_left hPower (div_nonneg hx ha.le)
      _ = a ^ 7 * x := by
        rw [pow_succ' a 7, ← mul_assoc, div_mul_cancel₀ _ ha.ne', mul_comm]
      _ ≤ D * (M * R) := hDerivative
      _ = (D * M) * R := (mul_assoc ..).symm
      _ ≤ ((C + D) * M) * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hM) hRpos.le

end QG.Scalar.Measurements.Stations
