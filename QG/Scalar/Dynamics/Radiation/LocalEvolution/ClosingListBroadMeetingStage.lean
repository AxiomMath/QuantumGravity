import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor

/-! The reached meeting scale pays both inverse-stage prices. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

private theorem meeting_stage_price {s t p q : ℝ}
    (ht : 1 ≤ t) (hst : t/2 ≤ s) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hqp : q ≤ p) :
    s^(-p) < 4 * t^(-q) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hHalf : 0 < t/2 := div_pos ht₀ (by norm_num)
  have hTwo : (2:ℝ)^p < 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp₁).trans_lt (by norm_num)
  calc
    s^(-p) ≤ (t/2)^(-p) :=
      Real.rpow_le_rpow_of_nonpos hHalf hst (neg_nonpos.mpr hp)
    _ = (2:ℝ)^p * t^(-p) := by
      rw [Real.div_rpow ht₀.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
    _ < 4 * t^(-p) := mul_lt_mul_of_pos_right hTwo (Real.rpow_pos_of_pos ht₀ _)
    _ ≤ 4 * t^(-q) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hqp)) (by norm_num)

/-- Uniformly over meeting scales above the energy floor, both actual stage
prices lie below the corresponding multiples of the opening-stage prices. -/
theorem broad_meeting_stage (c : Constants) {W : Windows} (hW : TrialOnsets W)
    {L d : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, L n^(99/100:ℝ)/4 ≤ d n) :
    ∀ᶠ n in atTop, L n^(98/100:ℝ) ≤ d n ∧ ∀ B : ℝ, d n/8 ≤ c.mass * B →
      1 ≤ W.stage B ∧
      (W.stage B : ℝ)^(-(3/4):ℝ) < 4 * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ) ∧
      (W.stage B : ℝ)^(-(2/3):ℝ) < 4 * (W.stage (L n^5) : ℝ)^(-(5/8):ℝ) := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hPower : Tendsto (fun n => L n^(1/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hL
  have hStage := (broad_share_stage_top W).comp hL
  filter_upwards [hd, hL.eventually_ge_atTop 1, hPower.eventually_ge_atTop (max 4 (32*c.mass)),
    hStage.eventually_ge_atTop 1, hL.eventually (broad_clock_stage hW)]
    with n hn hl hGrow hShare₁ hClock
  have hl₀ : 0 < L n := zero_lt_one.trans_le hl
  have hPay (v : ℝ) (hv : v ≤ L n^(1/100:ℝ)) : L n^(98/100:ℝ) * v ≤ d n * 4 := calc
    _ ≤ L n^(98/100:ℝ) * L n^(1/100:ℝ) :=
      mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hl₀.le _)
    _ = L n^(99/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ d n * 4 := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).1 hn
  refine ⟨le_of_mul_le_mul_right (hPay 4 ((le_max_left _ _).trans hGrow)) (by norm_num), ?_⟩
  intro B hB
  have hScale : L n^(98/100:ℝ) ≤ B := by
    apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 32) hMass)
    calc
      _ ≤ d n * 4 := hPay _ ((le_max_right _ _).trans hGrow)
      _ ≤ B * (32*c.mass) := by linarith only [(div_le_iff₀ (by norm_num : (0:ℝ) < 8)).1 hB]
  have hShare : broadShareStage W (L n) ≤ (W.stage B : ℝ) :=
    Nat.cast_le.mpr (W.increasing hScale)
  have hOpening : broadShareStage W (L n) ≤ (W.stage (L n^5) : ℝ) := by
    apply Nat.cast_le.mpr (W.increasing ?_)
    rw [← Real.rpow_natCast (L n) 5]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hHalf : (W.stage (L n^5) : ℝ)/2 ≤ (W.stage B : ℝ) := by
    linarith only [hClock, hShare]
  have hTop := hShare₁.trans hOpening
  refine ⟨by exact_mod_cast hShare₁.trans hShare, ?_, ?_⟩
  · exact meeting_stage_price hTop hHalf (by norm_num) (by norm_num) (by norm_num)
  · exact meeting_stage_price hTop hHalf (by norm_num) (by norm_num) (by norm_num)

end QG.Scalar.Dynamics.Radiation
