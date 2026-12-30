import QG.ScalarModel.BlackHoles.ReservedPairs
import QG.ScalarModel.BlackHoles.Partners
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.Dagger

/-! Volume V · Scalar tests of the calibration at the stationary contact, including the
hard-cell volume correction. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Binding
open ScalarModel ScalarModel.BH ScalarModel.BH.Body

/-- The stationary Bose scale fixes the positive price. The dagger radius
fixes the volume ratio between the hard and stationary cells. -/
def calibration (radius : Radius) : Calibration radius where
  κ := Real.sqrt (boseScale (1 / 2) / (3 * Real.pi))
  χ := 2 * dagger radius.b
  price := by
    have h : 0 < boseScale (1 / 2) / (3 * Real.pi) := by
      unfold boseScale
      positivity
    exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
  volume := by
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · linarith [radius.limit.1]
    · linarith [radius.limit.2]

variable {radius : Radius}

private theorem boseScale_eq (p : Calibration radius) (hard : Bool) :
    boseScale (if hard then dagger radius.b else 1 / 2) = 3 * Real.pi * (kappa p hard) ^ 2 := by
  have stationary : 3 * Real.pi * p.κ ^ 2 = boseScale (1 / 2) := by
    rw [p.price.2, mul_div_cancel₀ _ (by positivity)]
  cases hard
  · simpa [kappa] using stationary.symm
  have hχ := zero_le_one.trans p.volume.1.1
  have scaled : dagger radius.b = (1 / 2) * p.χ := by linarith [p.volume.2]
  simp only [kappa, ite_true, mul_pow, ← mul_assoc, stationary]
  rw [scaled]
  unfold boseScale
  have scale : 3 * (4 * Real.pi * (1 / 2 * p.χ) ^ 3 / 3) * Real.pi ^ 2 / 30 =
      (3 * (4 * Real.pi * (1 / 2) ^ 3 / 3) * Real.pi ^ 2 / 30) * p.χ ^ 3 := by ring
  rw [scale, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hχ, ← Real.rpow_mul_natCast hχ]
  norm_num

/-- In each cell the thermal probe at the prescribed gap is in balance,
and the current changes sign across the body occupation. -/
theorem calibrationTest (p : Calibration radius) : Body.calibrationTest p := by
  refine ⟨boseScale_eq p true, ?_⟩
  intro x _ hard θ hθ
  dsimp only
  have balance : thermal (gap p x hard) =
      Body.occupation (if hard then dagger radius.b else 1 / 2) x := by
    unfold thermal gap Body.occupation
    rw [boseScale_eq p hard]
    ring_nf
  have swap (n z : ℝ) : current θ n z = Real.sin θ ^ 2 * (n - z) := by
    unfold current
    ring
  constructor
  · rw [balance, swap, sub_self, mul_zero]
  · intro z
    rw [swap]
    have h := sq_pos_of_ne_zero hθ
    exact ⟨(mul_pos_iff_of_pos_left h).trans sub_pos,
      by rw [← mul_zero (Real.sin θ ^ 2), mul_lt_mul_iff_right₀ h, sub_neg]⟩

private theorem priceGap (p : Calibration radius) (hard : Bool) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun W => charge p hard W *
      (charge p hard (W + x * W ^ (1 / 4 : ℝ)) - charge p hard W))
      atTop (𝓝 (gap p x hard)) := by
  have hd : HasDerivAt (fun t : ℝ => (1 + x * t) ^ (3 / 8 : ℝ)) (x * (3 / 8)) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul x).const_add 1).rpow_const
      (p := 3 / 8) (Or.inl (by norm_num))
    simpa using h
  have small : Tendsto (fun W : ℝ => W ^ (-(3 / 4) : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop (by norm_num), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with W hW
    exact Real.rpow_pos_of_pos hW _
  have lim := (hd.tendsto_slope_zero_right.comp small).const_mul ((kappa p hard) ^ 2)
  rw [show gap p x hard = (kappa p hard) ^ 2 * (x * (3 / 8)) by unfold gap; ring]
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with W hW
  have quarter : W ^ (1 / 4 : ℝ) = W * W ^ (-(3 / 4) : ℝ) := by
    rw [show (1 / 4 : ℝ) = 1 + -(3 / 4) by norm_num, Real.rpow_add hW, Real.rpow_one]
  have inc : W + x * W ^ (1 / 4 : ℝ) = W * (1 + x * W ^ (-(3 / 4) : ℝ)) := by
    rw [quarter]
    ring
  have sq : (W ^ (-(3 / 4) : ℝ))⁻¹ = W ^ (3 / 8 : ℝ) * W ^ (3 / 8 : ℝ) := by
    rw [Real.rpow_neg hW.le, inv_inv, ← Real.rpow_add hW]
    norm_num
  simp only [Function.comp_apply, smul_eq_mul, zero_add, mul_zero, add_zero, Real.one_rpow,
    charge, inc, Real.mul_rpow hW.le (show 0 ≤ 1 + x * W ^ (-(3 / 4) : ℝ) by positivity), sq]
  ring

/-- The asymptotic one-quantum gap and the exact prices before and after
the hard-cell volume correction. -/
theorem twoPrices (p : Calibration radius) : Body.twoPrices p := by
  refine ⟨fun x hx hard => priceGap p hard x hx, ?_⟩
  intro a ha m hm e _ U h
  have hk := p.price.1
  have hχ := zero_lt_one.trans_le p.volume.1.1
  have hU : 0 < U := by unfold U; positivity
  have hvol : volumeChange p a e m = p.χ * ((U - e * m) / U) := by
    rw [p.volume.2]
    change 2 * dagger radius.b * (1 - e * m / U) = _
    rw [sub_div, div_self hU.ne']
  have hdiff := sub_pos.mpr h
  have scale : a * U = (m / p.κ) ^ (8 / 3 : ℝ) := mul_div_cancel₀ _ ha.ne'
  have pay : p.κ * (a * U) ^ (3 / 8 : ℝ) = m := by
    rw [scale, ← Real.rpow_mul (by positivity), show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num,
      Real.rpow_one, mul_div_cancel₀ _ hk.ne']
  rw [hvol]
  refine ⟨by positivity, by simpa [charge, kappa] using pay, ?_⟩
  have cost : a * (U - e * m) / (p.χ * ((U - e * m) / U)) = a * U / p.χ := by
    field_simp
  rw [charge, kappa, ite_eq_left rfl, cost, Real.div_rpow (by positivity) hχ.le]
  change p.κ * p.χ ^ (3 / 8 : ℝ) * ((a * U) ^ (3 / 8 : ℝ) / p.χ ^ (3 / 8 : ℝ)) = m
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact pay

private def inverseRootSlope (r t : ℝ) :=
  (1 - 4 * r ^ 2 * t ^ 3) / (2 * (Real.sqrt (daggerRadial r t)) ^ 3)

private theorem inverseRoot_deriv {r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (Real.sqrt (daggerRadial r s))⁻¹) (inverseRootSlope r t) t := by
  have hp : HasDerivAt (daggerRadial r) (-1 + 4 * r ^ 2 * t ^ 3) t := by
    convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 4).const_mul (r ^ 2))) using 1
    · funext s
      rfl
    · simp only [id_eq, zero_sub, mul_one]
      ring
  have hpos := daggerRadial_pos hr ht
  convert (hp.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne' using 1
  unfold inverseRootSlope
  field_simp
  ring

private theorem inverseRootSlope_intervalIntegrable {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (inverseRootSlope r) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  unfold inverseRootSlope
  have hroot : Continuous (fun t => Real.sqrt (daggerRadial r t)) := by
    unfold daggerRadial
    fun_prop
  refine (show Continuous (fun t : ℝ => 1 - 4 * r ^ 2 * t ^ 3) by fun_prop).continuousOn.div
    (continuous_const.mul (hroot.pow 3)).continuousOn ?_
  intro t ht
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 (daggerRadial_pos hr ht)).ne')

private theorem inverseRootSlope_integral :
    (∫ t in (0 : ℝ)..1, inverseRootSlope (0.5364 / 4) t) = 4 / 0.5364 - 1 := by
  have hr : (0 : ℝ) < 0.5364 / 4 := by norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => inverseRoot_deriv hr (by simpa only [Set.uIcc_of_le zero_le_one] using ht))
    (inverseRootSlope_intervalIntegrable hr)]
  simp only [daggerRadial, sub_self, one_pow, mul_one, zero_add,
    zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero, Real.sqrt_one, inv_one]
  rw [Real.sqrt_sq hr.le]
  norm_num

/-- Bound the difference by the derivative of the inverse root at the left phase. -/
private theorem daggerIntegrand_difference {b t : ℝ} (hb : b ∈ Set.Icc (0.5364 : ℝ) 0.5366)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let r₀ : ℝ := 0.5364 / 4
    let r := b / 4
    let q := daggerIntegrand r₀ t - daggerIntegrand r t
    0 ≤ q ∧ q ≤ ((b ^ 2 - (0.5364 : ℝ) ^ 2) / 14) * inverseRootSlope r₀ t := by
  dsimp only
  let r₀ : ℝ := 0.5364 / 4
  let r := b / 4
  let d₀ := Real.sqrt (daggerRadial r₀ t)
  let d := Real.sqrt (daggerRadial r t)
  let Δ := b ^ 2 - (0.5364 : ℝ) ^ 2
  change 0 ≤ daggerIntegrand r₀ t - daggerIntegrand r t ∧
    daggerIntegrand r₀ t - daggerIntegrand r t ≤ (Δ / 14) * inverseRootSlope r₀ t
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hposb : 0 < b := (by norm_num : (0 : ℝ) < 0.5364).trans_le hb.1
  have hr : 0 < r := by positivity
  have hd₀ : 0 < d₀ := Real.sqrt_pos.2 (daggerRadial_pos hr₀ ht)
  have hd : 0 < d := Real.sqrt_pos.2 (daggerRadial_pos hr ht)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hb.1 2)
  have ht₃ : t ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht.2 3
  have hdiff : daggerIntegrand r₀ t - daggerIntegrand r t =
      Δ * t ^ 3 / (16 * (d₀ * d * (d₀ + d))) := by
    by_cases hzero : t = 0
    · subst t
      norm_num [r₀, r, daggerIntegrand, daggerRadial]
    rw [daggerIntegrand_eq hr₀ ht hzero, daggerIntegrand_eq hr ht hzero]
    change (d₀⁻¹ - 1) / t - (d⁻¹ - 1) / t = _
    have hd₀sq : d₀ ^ 2 = daggerRadial r₀ t := Real.sq_sqrt (daggerRadial_pos hr₀ ht).le
    have hdsq : d ^ 2 = daggerRadial r t := Real.sq_sqrt (daggerRadial_pos hr ht).le
    have hfactor : (d - d₀) * (d₀ + d) = Δ * t ^ 4 / 16 := by
      calc
        _ = d ^ 2 - d₀ ^ 2 := by ring
        _ = _ := by rw [hd₀sq, hdsq]; unfold daggerRadial r₀ r Δ; ring
    calc
      _ = (d - d₀) / (d₀ * d * t) := by field_simp; ring
      _ = _ := by
        apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hd₀.ne' hd.ne') hzero)
          (by positivity)).2
        linear_combination 16 * d₀ * d * hfactor
  have hdle : d₀ ≤ d := by
    apply Real.sqrt_le_sqrt
    have h := mul_nonneg hΔ (pow_nonneg ht.1 4)
    unfold daggerRadial r₀ r Δ at *
    linarith
  rw [hdiff]
  have ht₀ := ht.1
  refine ⟨by positivity, ?_⟩
  have hden : 32 * d₀ ^ 3 ≤ 16 * (d₀ * d * (d₀ + d)) := by
    calc
      _ = 16 * (d₀ * d₀ * (d₀ + d₀)) := by ring
      _ ≤ _ := by gcongr
  have hslope : 7 / 8 ≤ 1 - 4 * r₀ ^ 2 * t ^ 3 := by
    have h := mul_le_mul_of_nonneg_left ht₃ (show 0 ≤ 4 * r₀ ^ 2 by positivity)
    unfold r₀ at *
    linarith
  calc
    _ ≤ Δ / (16 * (d₀ * d * (d₀ + d))) := by
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht₃ hΔ
    _ ≤ Δ / (32 * d₀ ^ 3) := div_le_div_of_nonneg_left hΔ (by positivity) hden
    _ ≤ _ := by
      unfold inverseRootSlope
      change Δ / (32 * d₀ ^ 3) ≤ Δ / 14 * ((1 - 4 * r₀ ^ 2 * t ^ 3) / (2 * d₀ ^ 3))
      calc
        _ = Δ / 14 * ((7 / 8) / (2 * d₀ ^ 3)) := by ring
        _ ≤ _ := by gcongr

/-- The dagger radius grows on the trial interval. Its relative increase is bounded
by that of the shooting phase measured from the left endpoint. -/
private theorem dagger_compare {b : ℝ} (hb : b ∈ Set.Icc (0.5364 : ℝ) 0.5366) :
    dagger 0.5364 ≤ dagger b ∧ (0.5364 : ℝ) * dagger b ≤ b * dagger 0.5364 := by
  have hleft : (0 : ℝ) < 0.5364 := by norm_num
  have hposb := hleft.trans_le hb.1
  let r₀ : ℝ := 0.5364 / 4
  let r := b / 4
  let Δ := b^2 - (0.5364 : ℝ)^2
  let I₀ := ∫ t in (0 : ℝ)..1, daggerIntegrand r₀ t
  let I := ∫ t in (0 : ℝ)..1, daggerIntegrand r t
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hr : 0 < r := by positivity
  have h₀ := daggerIntegrand_intervalIntegrable hr₀
  have h := daggerIntegrand_intervalIntegrable hr
  have hsub := h₀.sub h
  have hmono : I ≤ I₀ :=
    intervalIntegral.integral_mono_on zero_le_one h h₀
      (fun t ht => sub_nonneg.mp (daggerIntegrand_difference hb ht).1)
  have hdiffBound := intervalIntegral.integral_mono_on zero_le_one hsub
    ((inverseRootSlope_intervalIntegrable hr₀).const_mul (Δ / 14))
    (fun t ht => (daggerIntegrand_difference hb ht).2)
  rw [intervalIntegral.integral_sub h₀ h, intervalIntegral.integral_const_mul,
    inverseRootSlope_integral] at hdiffBound
  change I₀ - I ≤ Δ / 14 * (4 / 0.5364 - 1) at hdiffBound
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hb.1 2)
  have hfactor : Δ = (b - 0.5364) * (b + 0.5364) := by unfold Δ; ring
  have hδ : I₀ - I ≤ b - 0.5364 := by
    calc
      _ ≤ _ := hdiffBound
      _ ≤ Δ / 14 * 7 := by gcongr; norm_num
      _ ≤ _ := by
        rw [hfactor]
        have hmul := mul_le_mul_of_nonneg_left (show b + 0.5364 ≤ 2 by linarith [hb.2])
          (sub_nonneg.mpr hb.1)
        linarith
  rw [dagger_eq_regular hleft, dagger_eq_regular hposb]
  change 2 * Real.exp (-I₀) ≤ 2 * Real.exp (-I) ∧
    0.5364 * (2 * Real.exp (-I)) ≤ b * (2 * Real.exp (-I₀))
  constructor
  · gcongr
  · have hexp : 1 - (b - 0.5364) ≤ Real.exp (I - I₀) := by
      linarith [Real.add_one_le_exp (I - I₀)]
    have hb₁ : b ≤ 1 := by linarith [hb.2]
    have hleftLe : (0.5364 : ℝ) ≤ b * (1 - (b - 0.5364)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hb.1)]
    have hscaled := hleftLe.trans (mul_le_mul_of_nonneg_left hexp hposb.le)
    calc
      _ ≤ (b * Real.exp (I - I₀)) * (2 * Real.exp (-I)) :=
        mul_le_mul_of_nonneg_right hscaled (by positivity)
      _ = _ := by
        rw [show (b * Real.exp (I - I₀)) * (2 * Real.exp (-I)) =
          b * (2 * (Real.exp (I - I₀) * Real.exp (-I))) by ring, ← Real.exp_add]
        congr 3
        ring


/-- The strict fraction bound consumed by the certified idle-law clause. -/
abbrev ShellFractionBounds (radius : Radius) : Prop :=
  IdleLaw.shellFraction radius ∈ Set.Ioo (0.3665 : ℝ) 0.3675

/-- A single endpoint enclosure suffices for the whole shooting interval. -/
theorem shellFractionBounds (radius : Radius) : ShellFractionBounds radius := by
  have left := dagger_left_bounds
  obtain ⟨hmono, hrel⟩ := dagger_compare radius.shot.1.1
  have hpos : 0 < dagger radius.b := (by norm_num : (0 : ℝ) < 0.6248).trans (left.1.trans_le hmono)
  have hleftpos : 0 < dagger (0.5364 : ℝ) := (by norm_num : (0 : ℝ) < 0.6248).trans left.1
  have hlo : 0.5364 / (0.624887 : ℝ) < radius.b / dagger radius.b := by
    calc
      _ < 0.5364 / dagger 0.5364 := by gcongr; exact left.2
      _ ≤ _ := (div_le_div_iff₀ hleftpos hpos).2 hrel
  have hhi : radius.b / dagger radius.b < 0.5366 / (0.6248 : ℝ) := by
    calc
      _ ≤ 0.5366 / dagger radius.b := by gcongr; exact radius.shot.1.1.2
      _ < _ := by gcongr; exact left.1.trans_le hmono
  have hlo3 := pow_lt_pow_left₀ hlo (by norm_num) (n := 3) (by decide)
  have hhi3 := pow_lt_pow_left₀ hhi (le_of_lt ((by norm_num : (0 : ℝ) < 0.5364 / 0.624887).trans hlo))
    (n := 3) (by decide)
  change 0.3665 < 1 - (radius.b / dagger radius.b) ^ 3 ∧
    1 - (radius.b / dagger radius.b) ^ 3 < 0.3675
  constructor <;> linarith

/-- The scalar tests use one calibration at one radius. -/
theorem contacts (p : Calibration radius) :
    Body.calibrationTest p ∧ Body.twoPrices p ∧ ShellFractionBounds radius :=
  ⟨calibrationTest p, twoPrices p, shellFractionBounds radius⟩

/-- The calibrated dimensionless entropy exponent in physical area units. -/
theorem areaExponent (c : Constants) (m : ℝ) :
    Body.exponent m = Body.area c m / (4 * c.G * c.hbar) := by
  have hlength : c.length ^ 2 = c.G * c.hbar :=
    Real.sq_sqrt (mul_nonneg c.gravity.le c.quantum.le)
  rw [Body.exponent, Body.area, mul_pow, mul_pow, hlength]
  field_simp [c.gravity.ne', c.quantum.ne']
  ring

end QG.Scalar.Binding
