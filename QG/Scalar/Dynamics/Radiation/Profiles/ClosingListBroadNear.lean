import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! The near dyads retain the broad rate with the smaller input energy cap. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem broad_near_log_power (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, (2 + Real.log (1 + l^2))^p ≤ a * l^(1/100 : ℝ) := by
  have hSq : Tendsto (fun l : ℝ => l^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSq.eventually
    (broad_radius_log_power p (show (0 : ℝ) < 1/200 by norm_num) ha)] with l hl hLog
  have hPow : (l^2)^(1/200 : ℝ) = l^(1/100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hl)]
    congr 1
    norm_num
  exact hLog.trans_eq (congrArg (a * ·) hPow)

theorem broad_near_price (c : Constants) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j R : ℝ}, 1 ≤ s → s ≤ l^(102/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1 + s) → 1 ≤ R →
      let u := wickVertexDyadicStageLength j
      let e := c.hbar / (24 * s * u)
      C * u^120 * s⁻¹ * ((R / l / e)^(3/2 : ℝ)) ≤ l^(-98/100 : ℝ) * R^(3/2 : ℝ) := by
  let K := 24 / c.hbar
  have hK : 0 < K := div_pos (by norm_num) c.quantum
  let M := 1 + C * K^(3/2 : ℝ)
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hC (Real.rpow_nonneg hK.le _))
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_near_log_power 122 (inv_pos.mpr hM)]
    with l hl hLog
  intro s j R hs hsMax hj hjMax hR u e
  have hl₀ := zero_lt_one.trans_le hl
  have hs₀ := zero_lt_one.trans_le hs
  have hR₀ := zero_le_one.trans hR
  have hu : 1 ≤ u := (wickVertexDyadic_stagePrice hs hj hjMax).1
  have hu₀ := zero_lt_one.trans_le hu
  have huJ : u ≤ 1 + j := by
    have hj₀ : 0 < j := by linarith
    have hLogJ : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by positivity),
      Real.log_le_sub_one_of_pos hj₀]
  have hRadiusSq : l^(102/100 : ℝ) ≤ l^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have huL : u ≤ 2 + Real.log (1 + l^2) := by
    linarith only [huJ, hjMax,
      Real.log_le_log (show 0 < 1 + s by positivity)
        (show 1 + s ≤ 1 + l^2 by linarith [hsMax.trans hRadiusSq])]
  have hInv : e⁻¹ = K * u * s := by
    dsimp only [e, K]
    rw [inv_div]
    ring
  have hRatio : R / l / e = K * u * s * l^(-1 : ℝ) * R := by
    rw [Real.rpow_neg_one, div_eq_mul_inv, div_eq_mul_inv, hInv]
    ring
  have hStage : (C * K^(3/2 : ℝ)) * u^(243/2 : ℝ) ≤ l^(1/100 : ℝ) := calc
    _ ≤ M * u^122 := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)) (by positivity) hM.le
    _ ≤ M * (M⁻¹ * l^(1/100 : ℝ)) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hu₀.le huL 122).trans hLog) hM.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have hRadius : s^(1/2 : ℝ) ≤ l^(51/100 : ℝ) := calc
    _ ≤ (l^(102/100 : ℝ))^(1/2 : ℝ) := Real.rpow_le_rpow hs₀.le hsMax (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
  have hStagePow : u^120 * u^(3/2 : ℝ) = u^(243/2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu₀]
    norm_num
  have hRadiusPow : s⁻¹ * s^(3/2 : ℝ) = s^(1/2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs₀]
    norm_num
  calc
    _ = (C * K^(3/2 : ℝ)) * (u^120 * u^(3/2 : ℝ)) * (s⁻¹ * s^(3/2 : ℝ)) *
        l^(-3/2 : ℝ) * R^(3/2 : ℝ) := by
      rw [hRatio, Real.mul_rpow (by positivity) hR₀,
        Real.mul_rpow (by positivity) (by positivity : 0 ≤ l^(-1 : ℝ)),
        Real.mul_rpow (by positivity) hs₀.le, Real.mul_rpow hK.le hu₀.le,
        ← Real.rpow_mul hl₀.le, neg_one_mul, neg_div]
      ring
    _ ≤ l^(1/100 : ℝ) * l^(51/100 : ℝ) * l^(-3/2 : ℝ) * R^(3/2 : ℝ) := by
      rw [hStagePow, hRadiusPow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hStage hRadius (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num

theorem broad_near_sum (H : Hilbert) (d : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ (s : Finset ℕ),
      (∀ i ∈ s, (2 : ℝ)^(d+i) ≤ l^(102/100 : ℝ)) →
      ∀ (v : ℕ → H.E) (B : ℝ), 0 ≤ B →
        (∀ i ∈ s, ‖v i‖ ≤ l^(-98/100 : ℝ) * B) →
        ‖∑ i ∈ s, v i‖ ≤ l^(-97/100 : ℝ) * B := by
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := min 1 (Real.log 2)
  have ha : 0 < a := lt_min one_pos hLog2
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_near_log_power 1 ha] with l hl hLog
  intro s hs v B hB hv
  have hl₀ := zero_lt_one.trans_le hl
  have hSq : 1 ≤ l^2 := one_le_pow₀ hl
  have hRadiusSq : l^(102/100 : ℝ) ≤ l^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hIndex (i : ℕ) (hi : i ∈ s) : (i : ℝ) ≤ Real.log (l^2) / Real.log 2 := by
    have h := Real.log_le_log (pow_pos (by norm_num : 0 < (2 : ℝ)) (d+i)) ((hs i hi).trans hRadiusSq)
    rw [Real.log_pow] at h
    exact (le_div_iff₀ hLog2).mpr ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left i d)) hLog2.le).trans h)
  let m := ⌊Real.log (l^2) / Real.log 2⌋₊
  have hCardNat : s.card ≤ m + 1 := by
    have hSub : s ⊆ Finset.range (m + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hIndex i hi)))
    simpa only [Finset.card_range] using Finset.card_le_card hSub
  have hLog₀ := Real.log_nonneg hSq
  have hCard : (s.card : ℝ) ≤ Real.log (l^2) / Real.log 2 + 1 :=
    (by exact_mod_cast hCardNat : (s.card : ℝ) ≤ (m : ℝ) + 1).trans
      (add_le_add (Nat.floor_le (div_nonneg hLog₀ hLog2.le)) le_rfl)
  have hScaled : (s.card : ℝ) * a ≤ 2 + Real.log (1 + l^2) := calc
    _ ≤ (Real.log (l^2) / Real.log 2 + 1) * a := mul_le_mul_of_nonneg_right hCard ha.le
    _ = Real.log (l^2) * (a / Real.log 2) + a := by ring
    _ ≤ Real.log (l^2) + 1 := add_le_add
      (mul_le_of_le_one_right hLog₀ ((div_le_one hLog2).mpr (min_le_right ..))) (min_le_left ..)
    _ ≤ _ := by
      have h := Real.log_le_log (by positivity : 0 < l^2) (show l^2 ≤ 1 + l^2 by linarith)
      linarith
  have hSize : (s.card : ℝ) ≤ l^(1/100 : ℝ) := (mul_le_mul_iff_of_pos_right ha).mp
    (hScaled.trans (by simpa only [pow_one, mul_comm a] using hLog))
  calc
    _ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, l^(-98/100 : ℝ)*B := Finset.sum_le_sum hv
    _ = (s.card : ℝ) * (l^(-98/100 : ℝ) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ l^(1/100 : ℝ) * (l^(-98/100 : ℝ) * B) :=
      mul_le_mul_of_nonneg_right hSize (mul_nonneg (Real.rpow_nonneg hl₀.le _) hB)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hl₀]; norm_num

end QG.Scalar.Dynamics.Radiation
