import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadMeetingStage
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! The opening-stage guard bounds the meeting-stage price and the
inverse-square annular cost, uniformly over the allowed radii. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Scattering
open Canonical.RadialDelay (Windows)
open private meeting_stage_price from QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadMeetingStage
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
open private radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem broad_guard_scales (c : Constants) {W : Windows} (hW : TrialOnsets W) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d B : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      d/8 ≤ c.mass*B → c.mass*B ≤ 8*d →
      let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
      (W.stage B:ℝ)^(-3/4:ℝ) < 4*q ∧
        ∀ s : ℝ, B^(2/3:ℝ) ≤ s → 2*(K/s^2) ≤ c.mass^2*(4*q) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hCoeff : 0 < c.mass^2*4 := by positivity
  have hPower : Tendsto (fun l : ℝ => l^5) atTop atTop :=
    tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (32*c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).eventually_ge_atTop (2*K/(c.mass^2*4)),
    (broad_share_stage_top W).eventually_ge_atTop 1, broad_clock_stage hW,
    hPower.eventually W.slow,
    hPower.eventually (broad_radius_log_power 1 (by norm_num : (0:ℝ) < 1/5) zero_lt_one)]
    with l hl hmGain hCost hShare₁ hClock hSlow hLog
  intro d B hd₀ _hd₁ hB₀ _hB₁ q
  have hl₀ := zero_lt_one.trans_le hl
  have hBmin : l^(98/100:ℝ) ≤ B := by
    apply (mul_le_mul_iff_right₀ (show 0 < 32*c.mass by positivity)).mp
    calc
      _ ≤ l^(1/100:ℝ)*l^(98/100:ℝ) :=
        mul_le_mul_of_nonneg_right hmGain (Real.rpow_nonneg hl₀.le _)
      _ = l^(99/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ (32*c.mass)*B := by linarith only [hd₀, hB₀]
  have hB := (Real.rpow_pos_of_pos hl₀ _).trans_le hBmin
  have hShare : broadShareStage W l ≤ (W.stage B:ℝ) := Nat.cast_le.mpr (W.increasing hBmin)
  have hOpening : broadShareStage W l ≤ (W.stage (l^5):ℝ) := by
    apply Nat.cast_le.mpr (W.increasing ?_)
    rw [← Real.rpow_natCast l 5]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hStage₁ := hShare₁.trans hOpening
  have hHalf : (W.stage (l^5):ℝ)/2 ≤ (W.stage B:ℝ) := by
    linarith only [hClock, hShare]
  have hStagePrice := meeting_stage_price (p := 3/4) (q := 23/32)
    hStage₁ hHalf (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa only [q, show (-(3/4):ℝ) = -3/4 by ring] using hStagePrice, ?_⟩
  have hStageMax : (W.stage (l^5):ℝ) ≤ l := calc
    _ ≤ 2 + Real.log (1+l^5) := by linarith only [hSlow]
    _ ≤ (l^5)^(1/5:ℝ) := by simpa only [pow_one, one_mul] using hLog
    _ = l := by rw [← Real.rpow_natCast l 5, ← Real.rpow_mul hl₀.le]; norm_num
  have hq : l⁻¹ ≤ q := calc
    _ = l^(-1:ℝ) := (Real.rpow_neg_one l).symm
    _ ≤ (W.stage (l^5):ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hStage₁) hStageMax (by norm_num)
    _ ≤ q := Real.rpow_le_rpow_of_exponent_le hStage₁ (by norm_num)
  intro s hs
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hB _).trans_le hs
  have hsMin : l^(3/5:ℝ) ≤ s := calc
    _ ≤ l^(49/75:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(98/100:ℝ))^(2/3:ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
    _ ≤ B^(2/3:ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hBmin (by norm_num)
    _ ≤ s := hs
  have hsSq : l^(6/5:ℝ) ≤ s^2 := calc
    _ = (l^(3/5:ℝ))^2 := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hsMin 2
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hs₀ 2)).mpr
  calc
    _ ≤ l^(1/5:ℝ)*(c.mass^2*4) := (div_le_iff₀ hCoeff).mp hCost
    _ = (c.mass^2*4) * (l⁻¹*l^(6/5:ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hl₀]
      norm_num [mul_comm]
    _ ≤ (c.mass^2*4) * (q*s^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hq hsSq (Real.rpow_nonneg hl₀.le _) ((inv_pos.mpr hl₀).le.trans hq)) hCoeff.le
    _ = _ := by ring

theorem broad_common_scale :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ Finset.Icc (j-7) (j+4), r j^(2/3:ℝ) ≤ r t ^ 16 := by
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with j hj t ht
  have hLeft := (Finset.mem_Icc.mp ht).1
  calc
    _ ≤ r j := Real.rpow_le_self_of_one_le (radialDyad_one_le j) (by norm_num)
    _ ≤ r t ^ 16 := by
      unfold r
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end QG.Scalar.Dynamics.Radiation
