import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutFloors

/-! The translated local error prices at radii above the dilation scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The three local prices share a summable radius decay, uniformly over the
dyadic windows above the dilation scale. -/
theorem broad_low_rate {c : Constants} {N : ℕ} (w : SplittingWindows N c) (m : ℕ)
    (A B C K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ L →
      ∀ i, L ≤ idealColourCutRadius w i →
      let s := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      ∀ {d : ℝ}, 0 ≤ d → d ≤ L*Real.sqrt (6*L/s)*L^(1/2 : ℝ) →
        A*u^122/s*d^3 +
          L*(K*(((1+6*L/s)^m*(2+24*u*(s/L)))*(B*u^122/s*d^2))/L*R^(1/2 : ℝ)) +
          C*(u^122*s⁻¹*d*(1+s/(L/R))) ≤ L^7*s^(-3/8 : ℝ) := by
  obtain ⟨S, hLog⟩ := eventually_atTop.mp
    (broad_radius_log_power 123 (η := 1/8) (a := 1) (by norm_num) one_pos)
  let M : ℝ := 27*A + 234*K*B*7^m + 6*C
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop M] with L hSL hML
  intro R hR hRL i hLs s u d hd hdMax
  have hL : 1 ≤ L := hR.trans hRL
  have hs : 1 ≤ s := hL.trans hLs
  have hR₀ := zero_lt_one.trans_le hR
  have hL₀ := zero_lt_one.trans_le hL
  have hs₀ := zero_lt_one.trans_le hs
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_le_one.trans hu
  have hJ : w.J i ≤ 1 + Real.log (1+s) := (w.stage i).2
  have hLen : u ≤ 1 + w.J i := by
    have hj₀ : 0 < w.J i := by linarith [(w.stage i).1]
    have hLogJ : 0 ≤ Real.log (w.J i) := Real.log_nonneg (by linarith [(w.stage i).1])
    unfold u wickVertexDyadicStageLength
    linarith only [Real.log_le_sub_one_of_pos hj₀,
      Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (w.J i) by positivity)]
  have hStage : u^123 ≤ s^(1/8 : ℝ) := calc
    _ ≤ (2 + Real.log (1+s))^123 :=
      pow_le_pow_left₀ hu₀ (by linarith only [hLen, hJ]) _
    _ ≤ _ := by simpa only [one_mul] using hLog s (hSL.trans hLs)
  have hStageLift : u^122 ≤ u^123 := pow_le_pow_right₀ hu (by decide)
  let q := s^(-(1/2 : ℝ))
  have hq₀ : 0 ≤ q := Real.rpow_nonneg hs₀.le _
  have hq₁ : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
  have hqTwo : q^2 ≤ q := by
    rw [pow_two]
    exact mul_le_of_le_one_right hq₀ hq₁
  have hqThree : q^3 ≤ q := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hq₀ (pow_le_one₀ hq₀ hq₁)
  have hLHalf : L^(1/2 : ℝ) * L^(1/2 : ℝ) = L := by
    rw [← Real.rpow_add hL₀]
    norm_num
  have hSix : (6 : ℝ)^(1/2 : ℝ) ≤ 3 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hSmall : d ≤ 3*L^2*q := calc
    _ ≤ L*Real.sqrt (6*L/s)*L^(1/2 : ℝ) := hdMax
    _ = (6 : ℝ)^(1/2 : ℝ) * L^2 * q := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hs₀.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hL₀.le, div_eq_mul_inv,
        ← Real.rpow_neg hs₀.le]
      change L*((6 : ℝ)^(1/2 : ℝ)*L^(1/2 : ℝ)*q)*L^(1/2 : ℝ) = _
      calc
        _ = (6 : ℝ)^(1/2 : ℝ)*L*(L^(1/2 : ℝ)*L^(1/2 : ℝ))*q := by ring
        _ = _ := by rw [hLHalf]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hSix (sq_nonneg _)) hq₀
  have hDSq : d^2 ≤ 9*L^4*q := calc
    _ ≤ (3*L^2*q)^2 := pow_le_pow_left₀ hd hSmall _
    _ = 9*L^4*q^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqTwo (by positivity)
  have hDCube : d^3 ≤ 27*L^6*q := calc
    _ ≤ (3*L^2*q)^3 := pow_le_pow_left₀ hd hSmall _
    _ = 27*L^6*q^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqThree (by positivity)
  have hDSix : d ≤ 3*L^6*q := hSmall.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 2 ≤ 6)) (by norm_num)) hq₀)
  have hRHalf : R^(1/2 : ℝ) ≤ L^2 := calc
    _ ≤ L^(1/2 : ℝ) := Real.rpow_le_rpow hR₀.le hRL (by norm_num)
    _ ≤ L^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = _ := by norm_num
  have hDR : d^2 * R^(1/2 : ℝ) ≤ 9*L^6*q := calc
    _ ≤ (9*L^4*q)*L^2 := mul_le_mul hDSq hRHalf (by positivity) (by positivity)
    _ = _ := by ring
  have hVolume : (1+6*L/s)^m ≤ (7 : ℝ)^m := by
    have hRatio : 6*L/s ≤ 6 := (div_le_iff₀ hs₀).mpr
      (mul_le_mul_of_nonneg_left hLs (by norm_num))
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hRatio]) _
  have hVelocity : (2+24*u*(s/L))/s ≤ 26*u := by
    have hUS : 1 ≤ u*s := one_le_mul_of_one_le_of_one_le hu hs
    have hRatio := mul_le_mul_of_nonneg_left (div_le_self hs₀.le hL)
      (show 0 ≤ 24*u by positivity)
    apply (div_le_iff₀ hs₀).mpr
    linarith only [hUS, hRatio]
  have hContact : (1+s/(L/R))/s ≤ 2 := by
    have hRatio : 1 ≤ L/R := (one_le_div hR₀).mpr hRL
    have hDiv := div_le_self hs₀.le hRatio
    apply (div_le_iff₀ hs₀).mpr
    linarith only [hs, hDiv]
  have hCancel (x y : ℝ) : L*(x/L*y) = x*y := by
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hL₀.ne']
  have hScalar : A*u^122/s*d^3 ≤ 27*A*(u^123*L^6*q) := calc
    _ ≤ A*u^122*d^3 :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hs) (by positivity)
    _ ≤ A*u^123*(27*L^6*q) := by gcongr
    _ = _ := by ring
  have hLinear :
      L*(K*(((1+6*L/s)^m*(2+24*u*(s/L)))*(B*u^122/s*d^2))/L*R^(1/2 : ℝ)) ≤
        (234*K*B*7^m)*(u^123*L^6*q) := calc
    _ = K*((1+6*L/s)^m*((2+24*u*(s/L))/s))*(B*u^122*(d^2*R^(1/2 : ℝ))) := by
      rw [hCancel]
      ring
    _ ≤ K*((7 : ℝ)^m*(26*u))*(B*u^122*(9*L^6*q)) := by gcongr
    _ = _ := by ring
  have hQuadratic : C*(u^122*s⁻¹*d*(1+s/(L/R))) ≤ 6*C*(u^123*L^6*q) := calc
    _ = C*(u^122*(d*((1+s/(L/R))/s))) := by ring
    _ ≤ C*(u^123*((3*L^6*q)*2)) := by gcongr
    _ = _ := by ring
  calc
    _ ≤ (27*A)*(u^123*L^6*q) + (234*K*B*7^m)*(u^123*L^6*q) +
        (6*C)*(u^123*L^6*q) := add_le_add (add_le_add hScalar hLinear) hQuadratic
    _ = M*(u^123*L^6*q) := by unfold M; ring
    _ ≤ L*(s^(1/8 : ℝ)*L^6*q) := by gcongr
    _ = L^7*s^(-3/8 : ℝ) := by
      have hRate : s^(1/8 : ℝ)*q = s^(-3/8 : ℝ) := by
        unfold q
        rw [← Real.rpow_add hs₀]
        norm_num
      rw [← hRate]
      ring

end QG.Scalar.Dynamics.Radiation
