import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The broad radius range pays both the annular edge and the count price. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem broad_radius_log_power (p : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, (2 + Real.log (1 + l))^p ≤ a * l^η := by
  have hFour : 0 < (4 : ℝ)^p := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (isLittleO_log_rpow_rpow_atTop (p : ℝ) hη).bound (div_pos ha hFour)] with l hl hLog hSmall
  have hl₀ := zero_lt_one.trans_le hl
  have hLog₀ := zero_le_one.trans hLog
  have hLog₂ : Real.log (1 + l) ≤ Real.log 2 + Real.log l := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hl₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hUpper : 2 + Real.log (1 + l) ≤ 4 * Real.log l := by
    linarith only [hLog₂, hLog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hSmall' : (Real.log l)^p ≤ (a / (4 : ℝ)^p) * l^η := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog₀ p),
      Real.norm_of_nonneg (Real.rpow_nonneg hl₀.le η)] using hSmall
  calc
    _ ≤ (4 * Real.log l)^p := pow_le_pow_left₀
      (by positivity [Real.log_nonneg (show 1 ≤ 1 + l by linarith)]) hUpper p
    _ = (4 : ℝ)^p * (Real.log l)^p := mul_pow _ _ _
    _ ≤ (4 : ℝ)^p * ((a / (4 : ℝ)^p) * l^η) := mul_le_mul_of_nonneg_left hSmall' hFour.le
    _ = _ := by field_simp

theorem broad_radius_price (c : Constants) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j R : ℝ}, 1 ≤ s → s ≤ l^(98/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1 + s) → 1 ≤ R →
      let u := wickVertexDyadicStageLength j
      let e := c.hbar / (24 * s * u)
      l^(1/100 : ℝ) / l < e ∧
        C * u^120 * s⁻¹ * ((l^(1/100 : ℝ) * R / l / e)^(3/2 : ℝ)) ≤
          l^(-98/100 : ℝ) * R^(3/2 : ℝ) := by
  let K := 24 / c.hbar
  have hK : 0 < K := div_pos (by norm_num) c.quantum
  let M := 1 + C * K^(3/2 : ℝ)
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC (Real.rpow_nonneg hK.le _))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    broad_radius_log_power 1 (show (0 : ℝ) < 1/100 by norm_num)
      (show 0 < 1 / (2 * K) by positivity),
    broad_radius_log_power 122 (show (0 : ℝ) < 3/200 by norm_num) (inv_pos.mpr hM)]
    with l hl hLog₁ hLog₂
  intro s j R hs hsMax hj hjMax hR u e
  have hl₀ := zero_lt_one.trans_le hl
  have hs₀ := zero_lt_one.trans_le hs
  have hR₀ := zero_lt_one.trans_le hR
  have hj₀ : 0 < j := by linarith
  have hLogJ : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hu : 1 ≤ u := by
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  have hu₀ := zero_lt_one.trans_le hu
  have he : 0 < e := by
    unfold e
    exact div_pos c.quantum (by positivity)
  have huJ : u ≤ 1 + j := by
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by positivity),
      Real.log_le_sub_one_of_pos hj₀]
  have hsL : s ≤ l := hsMax.trans (Real.rpow_le_self_of_one_le hl (by norm_num))
  have huL : u ≤ 2 + Real.log (1 + l) := by
    linarith only [huJ, hjMax,
      Real.log_le_log (show 0 < 1 + s by positivity) (show 1 + s ≤ 1 + l by linarith)]
  have hInv : e⁻¹ = K * u * s := by
    dsimp only [e, K]
    rw [inv_div]
    ring
  have hRatio (r : ℝ) : l^(1/100 : ℝ) * r / l / e = K * u * s * l^(-99/100 : ℝ) * r := by
    calc
      _ = (l^(1/100 : ℝ) / l) * e⁻¹ * r := by ring
      _ = _ := by
        rw [← Real.rpow_sub_one hl₀.ne', show (1/100 : ℝ) - 1 = -99/100 by norm_num, hInv]
        ring
  constructor
  · have huSmall : K * u ≤ (1/2 : ℝ) * l^(1/100 : ℝ) := calc
      _ ≤ K * ((1 / (2 * K)) * l^(1/100 : ℝ)) := mul_le_mul_of_nonneg_left
        (huL.trans (by simpa only [pow_one] using hLog₁)) hK.le
      _ = _ := by field_simp
    apply (div_lt_one he).mp
    calc
      _ = K * u * s * l^(-99/100 : ℝ) := by simpa only [mul_one] using hRatio 1
      _ ≤ ((1/2 : ℝ) * l^(1/100 : ℝ)) * l^(98/100 : ℝ) * l^(-99/100 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul huSmall hsMax hs₀.le (by positivity)) (by positivity)
      _ = (1/2 : ℝ) * (l^(1/100 : ℝ) * l^(98/100 : ℝ) * l^(-99/100 : ℝ)) := by ring
      _ = 1/2 := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num
      _ < 1 := by norm_num
  · have hStage : (C * K^(3/2 : ℝ)) * u^(243/2 : ℝ) ≤ l^(3/200 : ℝ) := calc
      _ ≤ M * u^122 := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_le_rpow_of_exponent_le hu (by norm_num))
          (by positivity) hM.le
      _ ≤ M * (M⁻¹ * l^(3/200 : ℝ)) := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hu₀.le huL 122).trans hLog₂) hM.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    have hRadius : s^(1/2 : ℝ) ≤ l^(49/100 : ℝ) := calc
      _ ≤ (l^(98/100 : ℝ))^(1/2 : ℝ) := Real.rpow_le_rpow hs₀.le hsMax (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
    have hStagePow : u^120 * u^(3/2 : ℝ) = u^(243/2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu₀]
      norm_num
    have hRadiusPow : s⁻¹ * s^(3/2 : ℝ) = s^(1/2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs₀]
      norm_num
    calc
      _ = (C * K^(3/2 : ℝ)) * (u^120 * u^(3/2 : ℝ)) * (s⁻¹ * s^(3/2 : ℝ)) *
          l^(-297/200 : ℝ) * R^(3/2 : ℝ) := by
        rw [hRatio, Real.mul_rpow (by positivity) hR₀.le,
          Real.mul_rpow (by positivity) (by positivity : 0 ≤ l^(-99/100 : ℝ)),
          Real.mul_rpow (by positivity) hs₀.le, Real.mul_rpow hK.le hu₀.le,
          ← Real.rpow_mul hl₀.le, show (-99/100 : ℝ) * (3/2) = -297/200 by norm_num]
        ring
      _ ≤ l^(3/200 : ℝ) * l^(49/100 : ℝ) * l^(-297/200 : ℝ) * R^(3/2 : ℝ) := by
        rw [hStagePow, hRadiusPow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hStage hRadius (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num

end QG.Scalar.Dynamics.Radiation
