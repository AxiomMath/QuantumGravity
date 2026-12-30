import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Factorial suppression of the exponential on a discarded spectral range. -/

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

local instance {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℝ ℂ _

private theorem conversion_norm_exp_term {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a : H →L[ℂ] H) (k : ℕ) :
    ‖((k.factorial : ℝ)⁻¹ • a ^ k)‖ ≤ ‖a‖ ^ k / (k.factorial : ℝ) := by
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases k with
  | zero =>
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' a (Nat.succ_pos k)

/-- If the discarded projection annihilates the first `n` powers on the
input, the exponential leakage is bounded by a weighted factorial tail. -/
theorem sharp_conversion_exp_tail {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (A R : H →L[ℂ] H) (hR : ‖R‖ ≤ 1) (n : ℕ) (v : H)
    (hzero : ∀ k < n, R ((A ^ k) v) = 0) :
    ‖R (exp A v)‖ ≤ ((2 : ℝ) ^ n)⁻¹ * Real.exp (2 * ‖A‖) * ‖v‖ := by
  let b (k : ℕ) : ℝ := (2 * ‖A‖) ^ k / (k.factorial : ℝ)
  have hb : HasSum b (Real.exp (2 * ‖A‖)) := by
    simpa only [b, div_eq_inv_mul, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (exp_series_hasSum_exp' (𝕂 := ℝ) (2 * ‖A‖))
  let term (k : ℕ) : H := R (((k.factorial : ℝ)⁻¹ • A ^ k) v)
  have ht : HasSum term (R (exp A v)) :=
    ((exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
      (ContinuousLinearMap.apply ℂ H v)).mapL R
  let C : ℝ := ((2 : ℝ) ^ n)⁻¹ * ‖v‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdom (k : ℕ) : ‖term k‖ ≤ C * b k := by
    by_cases hk : k < n
    · change ‖R ((k.factorial : ℝ)⁻¹ • (A ^ k) v)‖ ≤ C * b k
      rw [ContinuousLinearMap.map_smul_of_tower R, hzero k hk, smul_zero, norm_zero]
      exact mul_nonneg hC (by dsimp [b]; positivity)
    · have hpow : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (le_of_not_gt hk)
      have hratio : 1 ≤ ((2 : ℝ) ^ n)⁻¹ * 2 ^ k := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        exact hpow
      calc
        ‖term k‖ ≤ ‖((k.factorial : ℝ)⁻¹ • A ^ k) v‖ := by simpa only [term, one_mul] using R.le_of_opNorm_le hR (((k.factorial : ℝ)⁻¹ • A ^ k) v)
        _ ≤ ‖((k.factorial : ℝ)⁻¹ • A ^ k)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ ^ k / (k.factorial : ℝ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (conversion_norm_exp_term A k) (norm_nonneg _)
        _ ≤ (((2 : ℝ) ^ n)⁻¹ * 2 ^ k) * ((‖A‖ ^ k / (k.factorial : ℝ)) * ‖v‖) :=
          le_mul_of_one_le_left (by positivity) hratio
        _ = C * b k := by dsimp [C, b]; rw [mul_pow]; ring
  have hbound := hb.mul_left C
  have hsum := hbound.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  calc
    ‖R (exp A v)‖ = ‖∑' k, term k‖ := congrArg norm ht.tsum_eq.symm
    _ ≤ ∑' k, C * b k := (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hdom hbound.summable)
    _ = _ := by rw [hbound.tsum_eq]; dsimp [C]; ring

/-- A common truncation and error budget for the three signed shell steps.
The retained powers cost at most three times the one-step energy transfer
times the integer cube root. -/
theorem sharp_conversion_large_cut {α β C b : ℝ}
    (hα : 1 / 3 < α) (hαβ : α < β) (_hC : 0 ≤ C) (hb : 0 ≤ b) (m : ℕ) :
    ∀ᶠ d : ℝ in atTop,
      1 ≤ d ∧ d ^ α + 3 * b * (⌊d ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ d ^ β ∧
      ((2 : ℝ) ^ (⌊d ^ (1 / 3 : ℝ)⌋₊ + 1))⁻¹ *
        Real.exp (2 * (C * d ^ (1 / 16 : ℝ))) ≤ (1 / d ^ m) / 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < Real.log 2 / 2 := by positivity
  have hpowSmall : ∀ᶠ d : ℝ in atTop,
      (2 * C) * d ^ (-(13 / 48 : ℝ)) ≤ Real.log 2 / 2 := by
    have hlim := (tendsto_rpow_neg_atTop (y := 13 / 48) (by norm_num)).const_mul (2 * C)
    have hz : (2 * C) * (0 : ℝ) = 0 := mul_zero _
    rw [hz] at hlim
    exact (hlim.eventually (gt_mem_nhds hδ)).mono (fun _ hx => hx.le)
  have hslack : ∀ᶠ d : ℝ in atTop,
      d ^ (-(β - α)) + (3 * b) * d ^ (-(β - 1 / 3)) ≤ 1 := by
    have hβ : 1 / 3 < β := hα.trans hαβ
    have h1 := tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)
    have h2 := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul (3 * b)
    have hz : (0 : ℝ) + (3 * b) * 0 = 0 := by simp
    have hsum := h1.add h2
    rw [hz] at hsum
    exact (hsum.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hx => hx.le)
  have hlarge : Tendsto (fun d : ℝ => d ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hdecay := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (3 * (m : ℝ)) (Real.log 2 / 2) hδ).comp hlarge).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hpowSmall, hslack, hdecay] with d hd hs hsl hdec
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hroot : 0 ≤ d ^ (1 / 3 : ℝ) := Real.rpow_nonneg hd'.le _
  have hfloor : (⌊d ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ d ^ (1 / 3 : ℝ) := Nat.floor_le hroot
  refine ⟨hd, ?_, ?_⟩
  · calc
      _ ≤ d ^ α + (3 * b) * d ^ (1 / 3 : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 3 * b by positivity)) _
      _ = (d ^ (-(β - α)) + (3 * b) * d ^ (-(β - 1 / 3))) * d ^ β := by
        rw [add_mul, mul_assoc (3 * b), ← Real.rpow_add hd', ← Real.rpow_add hd']
        ring_nf
      _ ≤ d ^ β := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hsl (Real.rpow_nonneg hd'.le β)
  · let n := ⌊d ^ (1 / 3 : ℝ)⌋₊ + 1
    have hn : d ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by simpa only [n, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (d ^ (1 / 3 : ℝ))).le
    have hp : d ^ (1 / 16 : ℝ) = d ^ (-(13 / 48 : ℝ)) * d ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hd']
      norm_num
    have hs' : 2 * (C * d ^ (1 / 16 : ℝ)) ≤ (Real.log 2 / 2) * d ^ (1 / 3 : ℝ) := by
      rw [hp, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs hroot
    have hexp : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hdom : ((2 : ℝ) ^ n)⁻¹ * Real.exp (2 * (C * d ^ (1 / 16 : ℝ))) ≤
        Real.exp (-(Real.log 2 / 2) * d ^ (1 / 3 : ℝ)) := by
      rw [← hexp, ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hs', mul_le_mul_of_nonneg_right hn hlog.le]
    refine hdom.trans ?_
    have hpow : (d ^ (1 / 3 : ℝ)) ^ (3 * (m : ℝ)) = d ^ m := by
      rw [← Real.rpow_mul hd'.le, ← Real.rpow_natCast]
      congr 1
      ring
    change (d ^ (1 / 3 : ℝ)) ^ (3 * (m : ℝ)) * Real.exp (-(Real.log 2 / 2) * d ^ (1 / 3 : ℝ)) <
      1 / 3 at hdec
    rw [hpow] at hdec
    rw [div_right_comm, le_div_iff₀ (by positivity : 0 < d ^ m), mul_comm]
    exact hdec.le

end QG.Scalar.Dynamics.Radiation
