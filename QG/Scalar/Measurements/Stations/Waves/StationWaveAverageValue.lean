import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentScore
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentValue
import QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-! The odd time-average score is bounded by the values of its angular field. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Fields
open private stationChangeCost_angular from QG.Scalar.Measurements.Stations.Variation.StationChangeCost

set_option autoImplicit false

theorem stationWaveAverageValue (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ {v : Axis → Space3 → ℂ} {M : ℝ}, 0 ≤ M →
    (∀ i, ∀ a : Angle, ‖v i a.val‖ ≤ M) →
    ∀ m : ModeIndex, m.type = .odd → ‖stationWaveMomentScore c m v‖ ≤ C*M := by
  obtain ⟨K, hK, hMoment⟩ := stationWaveMomentValue
  let B := 2 / Real.sqrt (c.gamma * c.hbar)
  have hB : 0 ≤ B := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨B * K, mul_nonneg hB hK, ?_⟩
  intro v M hM hv m hm
  let a := angular m
  have ha6 : 6 ≤ a := stationChangeCost_angular hm
  have ha : 0 < a := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hSqrt : Real.sqrt (a / (a - 2)) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ ha2).2 ?_⟩
    linarith
  have hWeight : ‖(flightFrameTimeWeight c m : ℂ)‖ * a ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    change |Real.sqrt (a / (a - 2)) / Real.sqrt (c.gamma * c.hbar) / a| * a ≤ B
    rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ ha.ne']
    exact div_le_div_of_nonneg_right hSqrt (Real.sqrt_nonneg _)
  rw [stationWaveMomentScore, norm_mul]
  calc
    _ ≤ ‖(flightFrameTimeWeight c m : ℂ)‖ * (K * a * M) :=
      mul_le_mul_of_nonneg_left (hMoment hM hv m hm) (norm_nonneg _)
    _ = (‖(flightFrameTimeWeight c m : ℂ)‖ * a) * (K * M) := by ring
    _ ≤ B * (K * M) := mul_le_mul_of_nonneg_right hWeight (mul_nonneg hK hM)
    _ = (B * K) * M := (mul_assoc ..).symm

end QG.Scalar.Measurements.Stations
