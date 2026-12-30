import QG.Scalar.Fields.Newton.Profiles.NewtonColourCut
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform eventual plateau of the scalar occupation profile. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem stage_pow_div_eventually_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ s : ℝ in atTop, ∀ j : ℝ, 3 ≤ j → j ≤ 1 + Real.log (1 + s) → j ^ 33 / s ≤ c := by
  let K : ℝ := 2 * 2 ^ 33
  have hK : 0 < K := by dsimp only [K]; positivity
  have hshift : Tendsto (fun s : ℝ => 1 + s) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have hsmall := (isLittleO_log_rpow_rpow_atTop 33 (s := 1) one_pos).bound (div_pos hc hK)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hshift.eventually hsmall] with s hs hsmall_s
  intro j hj hj_log
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hj_nonneg : 0 ≤ j := by linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + s) := by linarith
  have hshift_nonneg : 0 ≤ 1 + s := by positivity
  have hlog_bound : Real.log (1 + s) ^ 33 ≤ c / K * (1 + s) := by
    simpa only [Real.rpow_ofNat, Real.rpow_one, Real.norm_of_nonneg hshift_nonneg,
      Real.norm_of_nonneg (pow_nonneg hlog_nonneg 33)] using hsmall_s
  apply (div_le_iff₀ hs_pos).2
  calc
    j ^ 33 ≤ (2 * Real.log (1 + s)) ^ 33 :=
      pow_le_pow_left₀ hj_nonneg (by linarith) _
    _ = (2 : ℝ) ^ 33 * Real.log (1 + s) ^ 33 := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ 33 * (c / K * (1 + s)) :=
      mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ ≤ (2 : ℝ) ^ 33 * (c / K * (2 * s)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc.le hK.le)) (by positivity)
    _ = (c / K * K) * s := by dsimp only [K]; ring
    _ = c * s := by rw [div_mul_cancel₀ _ hK.ne']

/-- The occupation profile equals one eventually, uniformly over the admissible stages. -/
theorem newtonColourCut_plateau {δ a E : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hE : 0 ≤ E) :
    ∀ᶠ s : ℝ in atTop, ∀ j : ℝ, 3 ≤ j → j ≤ 1 + Real.log (1 + s) →
      ∀ q y : ℝ, 0 ≤ q → q ≤ (1 / s) * E → y ≤ (j ^ 32 / s) * E →
        newtonColourCut δ a j q y = 1 := by
  let M : ℝ := 1 + a * E + E
  have hM : 0 < M := by dsimp only [M]; positivity
  let c : ℝ := (δ ^ 2 / 4) / M
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcM : c * M = δ ^ 2 / 4 := div_mul_cancel₀ _ hM.ne'
  have haE : 0 ≤ a * E := mul_nonneg ha.le hE
  have haE_le : a * E ≤ M := by dsimp only [M]; linarith
  have hE_le : E ≤ M := by dsimp only [M]; linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), stage_pow_div_eventually_le hc]
    with s hs hstage
  intro j hj hj_log q y hq hq_bound hy_bound
  have hj_pos : 0 < j := by linarith
  have hj_one : 1 ≤ j := by linarith
  have hpow (r : ℝ) (hr : r ≤ 33) : j ^ r / s ≤ c := by
    apply le_trans _ (hstage j hj hj_log)
    apply div_le_div_of_nonneg_right _ hs.le
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hj_one hr
  apply newtonColourCut_one δ a j q y hδ ha (by linarith) hq
  · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hj_pos.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _)).2
    calc
      a * q * j ^ (1 / 2 : ℝ) ≤ a * ((1 / s) * E) * j ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_bound ha.le) (by positivity)
      _ = (j ^ (1 / 2 : ℝ) / s) * (a * E) := by ring
      _ ≤ c * M := mul_le_mul (hpow _ (by norm_num)) haE_le haE hc.le
      _ = δ ^ 2 / 4 := hcM
      _ ≤ δ ^ 2 := by nlinarith
  · calc
      j ^ (1 / 64 : ℝ) * y ≤ j ^ (1 / 64 : ℝ) * ((j ^ 32 / s) * E) :=
        mul_le_mul_of_nonneg_left hy_bound (by positivity)
      _ = (j ^ (32 + 1 / 64 : ℝ) / s) * E := by
        rw [Real.rpow_add hj_pos, Real.rpow_ofNat]
        ring
      _ ≤ c * M := mul_le_mul (hpow _ (by norm_num)) hE_le hE hc.le
      _ = δ ^ 2 / 4 := hcM

end QG.Scalar.Fields
