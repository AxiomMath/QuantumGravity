import QG.ScalarModel.Observables

/-! The shell bounds on a unit ball in terms of its centre. -/

open Metric QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBallShell {b δ H s d w : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hH : 1 ≤ H) (hd : 0 ≤ d) (y : Space3) (hs : s^2 = max 4 ‖y‖)
    {sign : Prop}
    (h : (sign ∧ H = 1) ∨ (|w| < δ/(1+b)*H ∧
      ∃ k ∈ closedBall y 1, H < 1+b*‖k‖)) :
    (sign ∨ |w| < δ*(1+s^2)) ∧
    ∀ X ≥ (0:ℝ), X/(1+s^2+d)^15 ≤
      ((2+b)^13 * X/(1+H+d)^13)/(1+‖y‖)^2 := by
  have hNorm : ‖y‖ ≤ s ^ 2 := by
    rw [hs]
    exact le_max_right _ _
  have hSize : H ≤ (1 + b) * (1 + s ^ 2) := by
    rcases h with ⟨_, rfl⟩ | ⟨_, k, hk, hHk⟩
    · nlinarith only [hb, sq_nonneg s, mul_nonneg hb.le (sq_nonneg s)]
    · have hDist : ‖k - y‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_eq_norm] using hk
      have hK : ‖k‖ ≤ 1 + s ^ 2 := calc
        ‖k‖ = ‖(k - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖k - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 1 + s ^ 2 := add_le_add hDist hNorm
      calc
        H ≤ 1 + b * ‖k‖ := hHk.le
        _ ≤ 1 + b * (1 + s ^ 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hK hb.le)
        _ ≤ (1 + b) * (1 + s ^ 2) := by nlinarith only [sq_nonneg s]
  constructor
  · rcases h with ⟨hSign, _⟩ | ⟨hw, _⟩
    · exact Or.inl hSign
    · right
      calc
        |w| < δ / (1 + b) * H := hw
        _ ≤ δ / (1 + b) * ((1 + b) * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left hSize (by positivity)
        _ = δ * (1 + s ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · intro X hX
    have hCentre : 1 + ‖y‖ ≤ 1 + s ^ 2 + d := by linarith only [hNorm, hd]
    have hShell : 1 + H + d ≤ (2 + b) * (1 + s ^ 2 + d) := by
      nlinarith only [hSize, sq_nonneg s, hd, mul_nonneg hb.le hd]
    have hShellPos : 0 < 1 + H + d := by linarith only [hH, hd]
    have hFactor : 0 < 2 + b := by positivity
    calc
      X / (1 + s ^ 2 + d) ^ 15 =
          ((2 + b) ^ 13 * X / ((2 + b) * (1 + s ^ 2 + d)) ^ 13) / (1 + s ^ 2 + d) ^ 2 := by
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 13 hFactor.ne'), div_div, ← pow_add]
      _ ≤ ((2 + b) ^ 13 * X / (1 + H + d) ^ 13) / (1 + s ^ 2 + d) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hShellPos 13)
          (pow_le_pow_left₀ hShellPos.le hShell 13)
      _ ≤ ((2 + b) ^ 13 * X / (1 + H + d) ^ 13) / (1 + ‖y‖) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hCentre 2)

end QG.Scalar.Measurements.Stations
