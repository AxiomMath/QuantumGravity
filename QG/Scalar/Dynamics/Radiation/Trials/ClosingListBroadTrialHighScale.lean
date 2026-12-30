import QG.Scalar.Fields.Newton.Evolution.HighLiveShell

/-! Scale bounds for the dyads retained at a high-clock trial. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Windows)
open Fields (HighLive high_near_scale)
open Scattering (TrialOnsets)

set_option autoImplicit false

/-- Each retained dyad inherits the high-clock stage and the tighter
live-bank bounds on the rescaled energy. -/
theorem broad_trial_high_scale {W : Windows} (hW : TrialOnsets W) {a : ℝ} (ha : 0 < a)
    (i₀ j₀ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ} {B : Finset ℕ}, 0 ≤ d → d ≤ 1 → d^2 ≤ a/4 →
    (broadShareStage W l)^(-6:ℝ) < d^2 → l^(99/100:ℝ) ≤ l*d^2 →
    HighLive a (l*d^2) B → ∀ i ∈ B, let j := W.stage (scale i)
      i₀ ≤ i ∧ j₀ ≤ j ∧ 1 ≤ d * (1 + (j:ℝ))^3 ∧ 1 ≤ l / scale i ∧
        l / scale i ≤ (1+(j:ℝ))^7 ∧ a/2 ≤ l / scale i * d^2 ∧ l / scale i * d^2 ≤ 2*a := by
  filter_upwards [high_near_scale hW ha zero_lt_one i₀ j₀, eventually_gt_atTop (0 : ℝ),
    (broad_share_stage_top W).eventually_ge_atTop 1] with l hNear hl hShare
  intro d B hd hd₁ hSmall hFloor hClock hLive i hi
  have hEnergy : 0 < l * d ^ 2 := (Real.rpow_pos_of_pos hl _).trans_le hClock
  obtain ⟨hLow, hHigh⟩ := (hLive.move hEnergy
    (show l * d ^ 2 ∈ Icc (31/32 * (l * d ^ 2)) (33/32 * (l * d ^ 2)) from
      ⟨by linarith only [hEnergy], by linarith only [hEnergy]⟩)).1 i hi
  have hTwo : d ^ 2 ≤ (2 : ℝ) :=
    (pow_le_pow_left₀ hd hd₁ 2).trans (by norm_num)
  obtain ⟨hi₀, hj₀, hGeom⟩ := hNear (d ^ 2) hTwo (by simpa only [one_mul] using hFloor.le)
    ((div_le_self (Real.rpow_nonneg hl.le _) (by norm_num : (1 : ℝ) ≤ 4)).trans hClock)
    i (by linarith only [hLow, hEnergy]) (by linarith only [hHigh, hEnergy])
  have hRadius : 0 < scale i := by unfold scale; positivity
  have hRadiusUpper : scale i ≤ l := by
    apply le_of_mul_le_mul_left _ ha
    calc
      a * scale i ≤ 2 * (l * d ^ 2) := hHigh
      _ ≤ 2 * (l * (a / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSmall hl.le) (by norm_num)
      _ ≤ a * l := by nlinarith only [mul_nonneg ha.le hl.le]
  have hSharePos : 0 < broadShareStage W l := zero_lt_one.trans_le hShare
  have hStage : broadShareStage W l ≤ 1 + (W.stage (scale i) : ℝ) :=
    hGeom.stageLower.trans (le_add_of_nonneg_left zero_le_one)
  have hPaidSquare : 1 ≤ d ^ 2 * (broadShareStage W l) ^ 6 := by
    rw [Real.rpow_neg hSharePos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div] at hFloor
    exact (div_le_iff₀ (pow_pos hSharePos 6)).mp hFloor.le
  have hPaid : 1 ≤ d * (1 + (W.stage (scale i) : ℝ)) ^ 3 := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [one_pow, mul_pow, ← pow_mul]
    exact hPaidSquare.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hSharePos.le hStage 6) (sq_nonneg d))
  refine ⟨hi₀, hj₀, hPaid, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hRadius).mpr (by simpa only [one_mul] using hRadiusUpper)
  · exact (div_le_iff₀ hRadius).mpr (by simpa only [add_comm] using hGeom.reciprocal)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hRadius]
    linarith only [hHigh]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hRadius]
    linarith only [hLow]

end QG.Scalar.Dynamics.Radiation
