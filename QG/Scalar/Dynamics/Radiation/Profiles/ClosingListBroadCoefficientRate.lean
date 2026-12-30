import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! The local cubic coefficients obey the broad normalization bounds. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem broad_coefficient_rate (K : ℝ) (hK : 1 ≤ K) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s j R d : ℝ},
      1 ≤ s → s ≤ L^(102/100 : ℝ) → 3 ≤ j → j ≤ 1+Real.log (1+s) →
      1 ≤ R → L/R ≤ s → 0 ≤ d →
      let u := wickVertexDyadicStageLength j
      let κ := L^(11/1000 : ℝ)*R^(1/2 : ℝ)
      let A := L^(1/1000 : ℝ)
      (1+6*L/s)^(m+1)*d ≤ L*(144*u)^(m+1)*L^(1/10000 : ℝ) →
      K*u^122/s*d^3/L^2 ≤ A ∧
        K*((1+6*L/s)^m*(2+24*u*(s/L))*(K*u^122/s*d^2))/L*R^(1/2 : ℝ) ≤ κ*A ∧
        K*(u^122*s⁻¹*d*(1+s/(L/R))) ≤ κ^2*A := by
  let p := max 123 (m+1)
  let C := max (26*K^2) ((144 : ℝ)^(m+1))
  have hC : 0 < C := (by positivity : (0 : ℝ) < 144^(m+1)).trans_le (le_max_right _ _)
  have hK₀ := zero_le_one.trans hK
  have hSq : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hSq.eventually (broad_radius_log_power p
      (by norm_num : (0 : ℝ) < 1/20000) (inv_pos.mpr hC))] with L hL hLog
  intro s j R d hs hsMax hj hjMax hR hRadius hd u κ A hInput
  let v := L^(1/10000 : ℝ)
  let x := L/s
  let a := 1+6*L/s
  let z := d/L
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ := zero_lt_one.trans_le hs
  have hR₀ := zero_lt_one.trans_le hR
  have hu : 1 ≤ u := (wickVertexDyadic_stagePrice hs hj hjMax).1
  have hu₀ := zero_le_one.trans hu
  have hv : 0 ≤ v := Real.rpow_nonneg hL₀.le _
  have hx : 0 ≤ x := div_nonneg hL₀.le hs₀.le
  have hz : 0 ≤ z := div_nonneg hd hL₀.le
  have haEq : a = 1+6*x := by dsimp only [a, x]; rw [mul_div_assoc]
  have ha : 1 ≤ a := by
    rw [haEq]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hx)
  have hxA : x ≤ a := by rw [haEq]; linarith only [hx]
  have huJ : u ≤ 1+j := by
    have hj₀ : 0 < j := by linarith
    have hLogJ : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by positivity),
      Real.log_le_sub_one_of_pos hj₀]
  have hsSq : L^(102/100 : ℝ) ≤ L^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have huLog : u ≤ 2+Real.log (1+L^2) := by
    linarith only [huJ, hjMax, Real.log_le_log (show 0 < 1+s by positivity)
      (add_le_add le_rfl (hsMax.trans hsSq))]
  have hLog' : (2+Real.log (1+L^2))^p ≤ C⁻¹*v := by
    have hPower : (L^2)^(1/20000 : ℝ) = v := by
      dsimp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
      norm_num
    exact hLog.trans_eq (congrArg (C⁻¹ * ·) hPower)
  have hStage : C*u^p ≤ v := calc
    _ ≤ C*(C⁻¹*v) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hu₀ huLog p).trans hLog') hC.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have hLarge : 26*K^2*u^123 ≤ v :=
    (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hu (le_max_left 123 (m+1)))
      (by positivity) hC.le).trans hStage
  have hWeight : (144*u)^(m+1) ≤ v := by
    rw [mul_pow]
    exact (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hu (le_max_right 123 (m+1)))
      (by positivity) hC.le).trans hStage
  have hSmall : 2*(K*u^122) ≤ v := calc
    _ = (2*K)*u^122 := by ring
    _ ≤ (26*K^2)*u^123 := mul_le_mul
      (by nlinarith only [hK₀, mul_nonneg hK₀ (sub_nonneg.mpr hK)])
      (pow_le_pow_right₀ hu (by decide)) (by positivity) (by positivity)
    _ ≤ _ := hLarge
  have hScalar : K*u^122 ≤ v :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ K*u^122) (by norm_num : (1 : ℝ) ≤ 2)).trans hSmall
  have hRaw : a^(m+1)*d ≤ L*v^2 := calc
    _ ≤ L*(144*u)^(m+1)*v := hInput
    _ ≤ L*v*v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight hL₀.le) hv
    _ = _ := by ring
  have hAD : a^(m+1)*z ≤ v^2 := by
    dsimp only [z]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hL₀).mpr (by simpa only [mul_comm L (v^2)] using hRaw)
  have hWeighted : a^m*z ≤ v^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_succ m)) hz).trans hAD
  have hzAD : z ≤ a^m*z := le_mul_of_one_le_left hz (one_le_pow₀ ha)
  have hzBound : z ≤ v^2 := hzAD.trans hWeighted
  have hxAD : x*(a^m*z) ≤ v^2 := calc
    _ ≤ a*(a^m*z) := mul_le_mul_of_nonneg_right hxA (by positivity [zero_le_one.trans ha])
    _ = a^(m+1)*z := by rw [← mul_assoc, ← pow_succ']
    _ ≤ _ := hAD
  have hxZ : x*z ≤ v^2 := (mul_le_mul_of_nonneg_left hzAD hx).trans hxAD
  have hxR : x ≤ R :=
    (div_le_iff₀ hs₀).mpr (by simpa only [mul_comm s R] using (div_le_iff₀ hR₀).mp hRadius)
  have hProduct : (2*x+24*u)*(a^m*z) ≤ 26*u*v^2 := calc
    _ = 2*(x*(a^m*z)) + (24*u)*(a^m*z) := by ring
    _ ≤ 2*v^2 + (24*u)*v^2 := add_le_add
      (mul_le_mul_of_nonneg_left hxAD (by norm_num)) (mul_le_mul_of_nonneg_left hWeighted (by positivity))
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg v)]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (K*u^122)*(x*z)*z^2 := by
        dsimp only [x, z]
        field_simp [hL₀.ne', hs₀.ne']
      _ ≤ v*v^2*(v^2)^2 := mul_le_mul (mul_le_mul hScalar hxZ (by positivity) hv)
        (pow_le_pow_left₀ hz hzBound 2) (by positivity) (by positivity)
      _ = v^7 := by ring
      _ ≤ _ := by
        dsimp only [v, A]
        rw [← Real.rpow_mul_natCast hL₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · calc
      _ = (K^2*u^122)*((2*x+24*u)*(a^m*z))*z*R^(1/2 : ℝ) := by
        change K*(a^m*(2+24*u*(s/L))*(K*u^122/s*d^2))/L*R^(1/2 : ℝ) = _
        generalize a^m = t
        dsimp only [x, z]
        field_simp [hL₀.ne', hs₀.ne']
      _ ≤ (K^2*u^122)*(26*u*v^2)*v^2*R^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hProduct (by positivity)) hzBound hz (by positivity))
          (by positivity)
      _ = (26*K^2*u^123)*v^4*R^(1/2 : ℝ) := by ring
      _ ≤ v^5*R^(1/2 : ℝ) := by
        rw [pow_succ' v 4]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLarge (by positivity)) (by positivity)
      _ ≤ (L^(11/1000 : ℝ)*A)*R^(1/2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [v, A]
        rw [← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_add hL₀]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := by dsimp only [κ]; ring
  · calc
      _ = (K*u^122)*(x*z+R*z) := by
        dsimp only [x, z]
        field_simp [hL₀.ne', hs₀.ne', hR₀.ne']
      _ ≤ (K*u^122)*(2*R*v^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ R*z + R*z := add_le_add (mul_le_mul_of_nonneg_right hxR hz) le_rfl
          _ = 2*R*z := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hzBound (by positivity)
      _ = (2*(K*u^122))*v^2*R := by ring
      _ ≤ v^3*R := by
        rw [pow_succ' v 2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)) hR₀.le
      _ ≤ (L^(22/1000 : ℝ)*A)*R := by
        apply mul_le_mul_of_nonneg_right _ hR₀.le
        dsimp only [v, A]
        rw [← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_add hL₀]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := by
        dsimp only [κ]
        rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_mul_natCast hR₀.le]
        norm_num
        ring

end QG.Scalar.Dynamics.Radiation
