import QG.Canonical.RadialDelay
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! Radial separation at the stage-dependent square floor and the grid sum price. -/

noncomputable section

open Filter
open QG.ScalarModel

namespace QG.Scalar.Dynamics.Radiation

open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false

theorem broad_radial_rate (c : Constants) (W : Canonical.RadialDelay.Windows)
    (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop,
      let N := 1+(W.stage L : ℝ)
      let J := (c.mass/c.hbar)^2 / N
      let b := L^(-1/100 : ℝ)
      L^(-3/20 : ℝ) ≤ J ∧ 1/N^3 * M / c.hbar ≤ J/2 ∧
      ∀ {x z : ℝ}, 1/N^3 ≤ x → 0 ≤ z → z ≤ 1/N^4 →
        L^(199/200 : ℝ) ≤ L*(x^2/c.mass-b) ∧ z^2/c.mass+b < (x^2/c.mass-b)/4 := by
  let S := (c.mass/c.hbar)^2
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hS : 0 < S := by dsimp only [S]; positivity [c.quantum]
  have hStage : Tendsto (fun L => (W.stage L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.unbounded
  filter_upwards [eventually_ge_atTop (1 : ℝ), W.slow,
    broad_radius_log_power 1 (by norm_num : (0 : ℝ) < 1/2000) (show (0 : ℝ) < 1 by norm_num),
    hStage.eventually_ge_atTop (max 4 (2*M/c.hbar/S)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).eventually_ge_atTop
      (max S⁻¹ (2*c.mass)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).eventually_ge_atTop 8]
    with L hL hSlow hLog hStageLarge hConst hEight
  intro N J b
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₄ : 4 ≤ N := (le_max_left ..).trans (hStageLarge.trans (le_add_of_nonneg_left zero_le_one))
  have hN₀ : 0 < N := by linarith only [hN₄]
  have hN : N ≤ L^(1/2000 : ℝ) := calc
    _ ≤ 2+Real.log (1+L) := by dsimp only [N]; linarith only [hSlow]
    _ ≤ _ := by simpa only [pow_one, one_mul] using hLog
  have hSBound : L^(-1/500 : ℝ) ≤ S := by
    rw [show (-1/500 : ℝ) = -(1/500) by norm_num, Real.rpow_neg hL₀.le]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hS) ((le_max_left ..).trans hConst)
  have hN₆ : N^6 ≤ L^(3/1000 : ℝ) := calc
    _ ≤ (L^(1/2000 : ℝ))^6 := pow_le_pow_left₀ hN₀.le hN 6
    _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · change L^(-3/20 : ℝ) ≤ S/N
    apply (le_div_iff₀ hN₀).mpr
    calc
      _ ≤ L^(-3/20 : ℝ)*L^(1/2000 : ℝ) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = L^(-299/2000 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ L^(-1/500 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ _ := hSBound
  · have hNStage : 2*M/c.hbar/S ≤ N :=
      (le_max_right ..).trans (hStageLarge.trans (le_add_of_nonneg_left zero_le_one))
    have hMN : 2*(M/c.hbar) ≤ S*N := by
      rw [← mul_div_assoc]
      simpa only [mul_comm] using (div_le_iff₀ hS).mp hNStage
    have hN₂₃ : N^2 ≤ N^3 := pow_le_pow_right₀ (by linarith only [hN₄]) (by decide)
    change 1/N^3*M/c.hbar ≤ S/N/2
    calc
      _ = (M/c.hbar)/N^3 := by ring
      _ ≤ (M/c.hbar)/N^2 := div_le_div_of_nonneg_left
        (div_nonneg hM c.quantum.le) (by positivity) hN₂₃
      _ ≤ (S*N/2)/N^2 := div_le_div_of_nonneg_right (by linarith only [hMN]) (by positivity)
      _ = _ := by field_simp [hN₀.ne']
  · intro x z hx hz hzMax
    have hx₀ : 0 < x := (by positivity : 0 < 1/N^3).trans_le hx
    have hX : 2*L^(-1/200 : ℝ) ≤ x^2/c.mass := by
      apply (le_div_iff₀ hMass).mpr
      calc
        _ = (2*c.mass)*L^(-1/200 : ℝ) := by ring
        _ ≤ L^(1/500 : ℝ)*L^(-1/200 : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_max_right ..).trans hConst) (by positivity)
        _ = L^(-3/1000 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
        _ ≤ 1/N^6 := by
          rw [show (-3/1000 : ℝ) = -(3/1000) by norm_num, Real.rpow_neg hL₀.le, one_div]
          exact inv_anti₀ (by positivity) hN₆
        _ = (1/N^3)^2 := by simp only [div_pow, one_pow, ← pow_mul]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hx 2
    have hB : 8*b ≤ L^(-1/200 : ℝ) := calc
      _ ≤ L^(1/200 : ℝ)*b := mul_le_mul_of_nonneg_right hEight (by dsimp only [b]; positivity)
      _ = _ := by dsimp only [b]; rw [← Real.rpow_add hL₀]; norm_num
    have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
    constructor
    · calc
        _ = L*L^(-1/200 : ℝ) := by
          rw [show (199/200 : ℝ) = 1+(-1/200) by norm_num, Real.rpow_add hL₀, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hX, hB, hb₀]) hL₀.le
    · have hRatio : 4*(1/N^4) ≤ 1/N^3 := by
        calc
          _ = 4/N^4 := by ring
          _ ≤ N/N^4 := div_le_div_of_nonneg_right hN₄ (by positivity)
          _ = _ := by field_simp [hN₀.ne']
      have hzX : 4*z ≤ x :=
        (mul_le_mul_of_nonneg_left hzMax (by norm_num)).trans (hRatio.trans hx)
      have hZ : 16*(z^2/c.mass) ≤ x^2/c.mass := by
        have hZ₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) hzX 2
        apply (le_div_iff₀ hMass).mpr
        calc
          _ = (4*z)^2 := by field_simp [hMass.ne']; ring
          _ ≤ _ := hZ₂
      have hPos : 0 < x^2/c.mass := by positivity
      linarith only [hX, hB, hZ, hPos]

theorem broad_grid_price (κ K p : ℝ) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (_hp : 0 < p)
    (m : ℕ) (hm : 2*(p+4) ≤ (m : ℝ)) :
    ∀ᶠ L : ℝ in atTop, ∀ {R D z : ℝ}, 1 ≤ R → R ≤ L^(41/100 : ℝ) →
      0 ≤ D → 0 ≤ z → z ≤ L^(1/10000 : ℝ) →
      (L+1)*(((L*L^(-1/100 : ℝ))^m)⁻¹*((κ+K*z)^m*(2*D*R^m))) ≤ L^(-p)*D := by
  let C := κ+K
  have hC : 0 ≤ C := add_nonneg hκ hK
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4*C^m)]
    with L hL hLarge
  intro R D z hR hRMax hD hz hzMax
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let a := L*L^(-1/100 : ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  let u := (κ+K*z)*R/a
  have hu : 0 ≤ u := div_nonneg
    (mul_nonneg (add_nonneg hκ (mul_nonneg hK hz)) (zero_le_one.trans hR)) ha.le
  have hWidth : κ+K*z ≤ C*L^(1/10000 : ℝ) := by
    dsimp only [C]
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hκ (Real.one_le_rpow hL (by norm_num)))
      (mul_le_mul_of_nonneg_left hzMax hK)
  have hAEq : a = L^(99/100 : ℝ) := calc
    _ = L^(1 : ℝ)*L^(-1/100 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hU : u ≤ C*L^(-1/2 : ℝ) := calc
    _ ≤ (C*L^(1/10000 : ℝ)*L^(41/100 : ℝ))/a := div_le_div_of_nonneg_right
      (mul_le_mul hWidth hRMax (zero_le_one.trans hR) (by positivity)) ha.le
    _ = C*L^(-5799/10000 : ℝ) := by
      rw [hAEq, mul_assoc, ← Real.rpow_add hL₀, mul_div_assoc, ← Real.rpow_sub hL₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hC
  have hExponent : 2+(-1/2 : ℝ)*(m : ℝ) ≤ -p := by linarith only [hm]
  change (L+1)*((a^m)⁻¹*((κ+K*z)^m*(2*D*R^m))) ≤ _
  calc
    _ = (L+1)*(2*D*u^m) := by
      dsimp only [u]
      rw [div_pow, mul_pow (κ+K*z) R]
      ring
    _ ≤ (2*L)*(2*D*(C*L^(-1/2 : ℝ))^m) :=
      mul_le_mul (by linarith only [hL])
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hU m) (by positivity))
        (by positivity) (by positivity)
    _ = ((4*C^m)*L*L^((-1/2 : ℝ)*(m : ℝ)))*D := by
      rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le]
      ring
    _ ≤ (L*L*L^((-1/2 : ℝ)*(m : ℝ)))*D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge hL₀.le) (by positivity)) hD
    _ = L^(2+(-1/2 : ℝ)*(m : ℝ))*D := by rw [← pow_two, ← Real.rpow_two, ← Real.rpow_add hL₀]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hExponent) hD

end QG.Scalar.Dynamics.Radiation
