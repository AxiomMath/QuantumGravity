import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! The normalized profile estimates at the broad radius and stage bounds. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem broad_profile_rates (K : ℝ) (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j R : ℝ},
      l^(98/100 : ℝ) ≤ s → s ≤ l^(102/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1+s) → 1 ≤ R → R ≤ l^(41/100 : ℝ) →
      let M := K*j^12
      let κ := l^(11/1000 : ℝ)*R^(1/2 : ℝ)
      let p := l⁻¹*κ
      p*2 ≤ 1 ∧ M*(1+12*M)*(p*2)^12 ≤ l^(-9 : ℝ) ∧ (12*M)^2 ≤ l^η ∧
        (((11 : ℝ)+4)*(11+7)+12)*M^2*(p*2)^3 ≤ l^(-2966/1000 : ℝ)*R^(3/2 : ℝ) := by
  let δ := min η (1/1000 : ℝ)
  let C := (10^6 : ℝ)*(1+K)^2
  have hδ : 0 < δ := lt_min hη (by norm_num)
  have hδMax : δ ≤ (1/1000 : ℝ) := min_le_right _ _
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSq : Tendsto (fun l : ℝ => l^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hSq.eventually (broad_radius_log_power 24 (half_pos hδ) (inv_pos.mpr hC)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 784/1000)).eventually_ge_atTop 2]
    with l hl hLog hTwo
  intro s j R hsMin hsMax hj hjMax hR hRMax M κ p
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_le_one.trans hR
  have hj₁ : 1 ≤ j := by linarith
  have hj₀ := zero_le_one.trans hj₁
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hl₀ _).trans_le hsMin
  have hM : 0 ≤ M := mul_nonneg hK (pow_nonneg hj₀ _)
  have hRadiusSq : l^(102/100 : ℝ) ≤ l^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hjLog : j ≤ 2 + Real.log (1+l^2) := by
    linarith only [hjMax, Real.log_le_log (show 0 < 1+s by positivity)
      (show 1+s ≤ 1+l^2 by linarith [hsMax.trans hRadiusSq])]
  have hjPow : j^24 ≤ C⁻¹*l^δ := calc
    _ ≤ (2 + Real.log (1+l^2))^24 := pow_le_pow_left₀ hj₀ hjLog 24
    _ ≤ C⁻¹*(l^2)^(δ/2) := hLog
    _ = _ := by
      have hExp : ((2 : ℕ) : ℝ)*(δ/2) = δ := by push_cast; ring
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl₀.le, hExp]
  have hMLinear : 1+M ≤ (1+K)*j^12 := by
    dsimp only [M]
    nlinarith only [one_le_pow₀ (n := 12) hj₁]
  have hWeight : (10^6 : ℝ)*(1+M)^2 ≤ l^δ := calc
    _ ≤ (10^6 : ℝ)*((1+K)*j^12)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMLinear 2) (by norm_num)
    _ = C*j^24 := by dsimp only [C]; ring
    _ ≤ C*(C⁻¹*l^δ) := mul_le_mul_of_nonneg_left hjPow hC.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have hp : p = l^(-989/1000 : ℝ)*R^(1/2 : ℝ) := by
    dsimp only [p, κ]
    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hl₀]
    norm_num
  have hp₀ : 0 ≤ p := by rw [hp]; positivity
  have hpBound : p ≤ l^(-784/1000 : ℝ) := calc
    _ ≤ l^(-989/1000 : ℝ)*(l^(41/100 : ℝ))^(1/2 : ℝ) := by
      rw [hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀ hRMax (by norm_num)) (by positivity)
    _ = _ := by rw [← Real.rpow_mul hl₀.le, ← Real.rpow_add hl₀]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ l^(-784/1000 : ℝ)*l^(784/1000 : ℝ) :=
        mul_le_mul hpBound hTwo (by norm_num) (by positivity)
      _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  · have hCoeff : (4096 : ℝ)*(M*(1+12*M)) ≤ l^δ :=
      (show (4096 : ℝ)*(M*(1+12*M)) ≤ (10^6 : ℝ)*(1+M)^2 by
        nlinarith only [hM, sq_nonneg M]).trans hWeight
    calc
      _ ≤ M*(1+12*M)*(l^(-784/1000 : ℝ)*2)^12 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hpBound (by norm_num)) 12)
          (by positivity)
      _ = (4096*(M*(1+12*M)))*l^(-9408/1000 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hl₀.le]
        norm_num
        ring
      _ ≤ l^δ*l^(-9408/1000 : ℝ) := mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hl₀]
        exact Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hδMax])
  · exact ((show (12*M)^2 ≤ (10^6 : ℝ)*(1+M)^2 by
      nlinarith only [hM, sq_nonneg M]).trans hWeight).trans
      (Real.rpow_le_rpow_of_exponent_le hl (min_le_left _ _))
  · have hpThree : (p*2)^3 = 8*l^(-2967/1000 : ℝ)*R^(3/2 : ℝ) := by
      rw [hp, mul_pow, mul_pow, ← Real.rpow_mul_natCast hl₀.le, ← Real.rpow_mul_natCast hR₀]
      norm_num
      ring
    have hCoeff : (2256 : ℝ)*M^2 ≤ l^δ :=
      (show (2256 : ℝ)*M^2 ≤ (10^6 : ℝ)*(1+M)^2 by
        nlinarith only [hM, sq_nonneg M]).trans hWeight
    calc
      _ = (2256*M^2)*l^(-2967/1000 : ℝ)*R^(3/2 : ℝ) := by rw [hpThree]; ring
      _ ≤ (l^δ*l^(-2967/1000 : ℝ))*R^(3/2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hl₀]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hδMax])) (by positivity)

end QG.Scalar.Dynamics.Radiation
