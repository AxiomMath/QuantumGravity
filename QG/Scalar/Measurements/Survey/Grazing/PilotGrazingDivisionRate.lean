import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform decay for the division remainder and the spatial cutoff error. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem error_power {b : ℝ} (hb : 0 < b) (A s c : ℝ) (q m k : ℕ) :
    A*b^q * ((s*b^(9/8:ℝ))^m * ((c*b^(1/8:ℝ))⁻¹)^k) =
      (A*s^m*(c⁻¹)^k) * b^((q:ℝ)+(9/8)*(m:ℝ)-(1/8)*(k:ℝ)) := by
  have hL : (b^(9/8:ℝ))^m = b^((9/8)*(m:ℝ)) :=
    (Real.rpow_mul_natCast hb.le _ _).symm
  have hCut : ((b^(1/8:ℝ))⁻¹)^k = b^(-((1/8)*(k:ℝ))) := by
    rw [inv_pow, ← Real.rpow_mul_natCast hb.le, Real.rpow_neg hb.le]
  calc
    _ = (A*s^m*(c⁻¹)^k) * (b^(q:ℝ)*b^((9/8)*(m:ℝ))*b^(-((1/8)*(k:ℝ)))) := by
      rw [mul_pow s, mul_inv_rev, mul_pow, hL, hCut, Real.rpow_natCast]
      ring
    _ = _ := by rw [← Real.rpow_add hb, ← Real.rpow_add hb, sub_eq_add_neg]

/-- Both scale products grow as the eighth root of the schedule parameter.
The derivative order leaves enough decay to absorb their fixed prefactors. -/
theorem pilotGrazingDivisionRate {δ κ₀ : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (q r : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    let k := 8*(q+r+12)
    ∀ᶠ N : ℕ in atTop,
    let w := (N:ℝ)⁻¹
    let D := δ/(N:ℝ)
    let l := Real.sqrt (κ₀*(N:ℝ)^(9/4:ℝ))
    1 ≤ l*w ∧ 1 ≤ l*D ∧
    A*(N:ℝ)^q * (l^8*((l*D)⁻¹)^k + l^2*((l*w)⁻¹)^k) ≤ ((N:ℝ)⁻¹)^r := by
  intro k
  let s := Real.sqrt κ₀
  have hs : 0 < s := Real.sqrt_pos.2 hκ₀
  have hsδ : 0 < s*δ := mul_pos hs hδ
  let cost (c : ℝ) (m : ℕ) := A*s^m*(c⁻¹)^k
  let B := cost (s*δ) 8 + cost s 2
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow : Tendsto (fun N : ℕ => (N:ℝ)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp hNat
  filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_atTop.1 hNat B,
    tendsto_atTop.1 (hGrow.const_mul_atTop hs) 1,
    tendsto_atTop.1 (hGrow.const_mul_atTop hsδ) 1] with N hN hB hW hD
  intro w D l
  let b := (N:ℝ)
  have hb₁ : 1 ≤ b := by
    change 1 ≤ (N:ℝ)
    exact_mod_cast hN
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hl : l = s*b^(9/8:ℝ) := by
    change Real.sqrt (κ₀*b^(9/4:ℝ)) = Real.sqrt κ₀*b^(9/8:ℝ)
    rw [Real.sqrt_mul hκ₀.le, Real.sqrt_eq_rpow (b^(9/4:ℝ)), ← Real.rpow_mul hb.le]
    norm_num
  have hw : l*w = s*b^(1/8:ℝ) := by
    change l*b⁻¹ = _
    rw [hl]
    calc
      _ = s*(b^(9/8:ℝ)/b^(1:ℝ)) := by
        simp only [Real.rpow_one, div_eq_mul_inv, mul_assoc]
      _ = _ := by rw [← Real.rpow_sub hb]; norm_num
  have hd : l*D = (s*δ)*b^(1/8:ℝ) := by
    have he : l*D = δ*(l*w) := by
      change l*(δ/b) = δ*(l*b⁻¹)
      rw [div_eq_mul_inv]
      ring
    rw [he, hw]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact hw.symm ▸ hW
  · exact hd.symm ▸ hD
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hError (c : ℝ) (hc : 0 < c) (m : ℕ) (hm : m ≤ 8) :
      A*b^q * (l^m*((c*b^(1/8:ℝ))⁻¹)^k) ≤ cost c m * b^(-(r:ℝ)-1) := by
    have hExp : (q:ℝ)+(9/8)*(m:ℝ)-(1/8)*(k:ℝ) ≤ -(r:ℝ)-1 := by
      have hm' : (m:ℝ) ≤ 8 := by exact_mod_cast hm
      dsimp only [k]
      push_cast
      linarith
    rw [hl, error_power hb]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb₁ hExp)
      (by positivity)
  rw [hd, hw, mul_add]
  calc
    _ ≤ cost (s*δ) 8 * b^(-(r:ℝ)-1) + cost s 2 * b^(-(r:ℝ)-1) :=
      add_le_add (hError (s*δ) hsδ 8 le_rfl) (hError s hs 2 (by decide))
    _ = (B/b) * (b⁻¹)^r := by
      rw [← add_mul, sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one,
        Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
      dsimp only [B]
      ring
    _ ≤ (b⁻¹)^r := mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hb.le) _)
      ((div_le_iff₀ hb).2 (by simpa only [one_mul] using hB))

end QG.Scalar.Measurements.Stations
