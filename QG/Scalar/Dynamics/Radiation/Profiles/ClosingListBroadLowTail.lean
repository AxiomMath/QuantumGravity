import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summing the broad tail and absorbing the rapid restoration errors. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel.BH (r)

set_option autoImplicit false

private theorem broad_dyadic_rpow (a : ℝ) (n : ℕ) :
    (r n)^a = ((2 : ℝ)^a)^n := by
  rw [r, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem broad_low_tail :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℕ, ∀ (s : Finset ℕ), (∀ i ∈ s, L^32 < r (d+i)) →
      (∑ i ∈ s, L^7*r (d+i)^(-3/8 : ℝ)) ≤ L^(-4 : ℝ) := by
  let q := (2 : ℝ)^(-1/64 : ℝ)
  have hq₀ : 0 ≤ q := by positivity
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hGeo := summable_geometric_of_lt_one hq₀ hq
  let C := ∑' i : ℕ, q^i
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop C]
    with L hL hLarge
  intro d s hs
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hTerm (i : ℕ) (hi : i ∈ s) :
      L^7*r (d+i)^(-3/8 : ℝ) ≤ L^(-9/2 : ℝ)*q^i := by
    have hr : 0 < r (d+i) := by unfold r; positivity
    have hFar : r (d+i)^(-23/64 : ℝ) ≤ L^(-23/2 : ℝ) := calc
      _ ≤ (L^32)^(-23/64 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hL₀ _) (hs i hi).le (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul hL₀.le]; norm_num
    have hDecay : r (d+i)^(-1/64 : ℝ) ≤ q^i := by
      rw [broad_dyadic_rpow]
      exact pow_le_pow_of_le_one hq₀ hq.le (Nat.le_add_left i d)
    calc
      _ = L^7*(r (d+i)^(-23/64 : ℝ)*r (d+i)^(-1/64 : ℝ)) := by
        rw [← Real.rpow_add hr]
        norm_num
      _ ≤ L^7*(L^(-23/2 : ℝ)*q^i) := mul_le_mul_of_nonneg_left
        (mul_le_mul hFar hDecay (by positivity) (by positivity)) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_natCast L 7, ← Real.rpow_add hL₀]
        norm_num
  calc
    _ ≤ ∑ i ∈ s, L^(-9/2 : ℝ)*q^i := Finset.sum_le_sum hTerm
    _ = L^(-9/2 : ℝ)*(∑ i ∈ s, q^i) := (Finset.mul_sum ..).symm
    _ ≤ L^(-9/2 : ℝ)*C := mul_le_mul_of_nonneg_left
      (hGeo.sum_le_tsum s (fun i _ => pow_nonneg hq₀ i)) (by positivity)
    _ ≤ L^(-9/2 : ℝ)*L^(1/2 : ℝ) := mul_le_mul_of_nonneg_left hLarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

theorem broad_extreme_total (d : ℕ) : Summable (fun i : ℕ => r (d+i)^(-3/8 : ℝ)) := by
  let q := (2 : ℝ)^(-3/8 : ℝ)
  have hq₀ : 0 ≤ q := by positivity
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  simp only [broad_dyadic_rpow, pow_add]
  exact (summable_geometric_of_lt_one hq₀ hq).mul_left (q^d)

theorem broad_rapid_restore :
    ∀ᶠ L : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D →
      let d := L^(-120 : ℝ)*D
      L^100*d + 2*L^100*d + 2*(d+d) + (d+d) ≤ L^(-10 : ℝ)*D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).eventually_ge_atTop 9]
    with L hL hLarge
  intro D hD d
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPower : L^100*L^(-120 : ℝ) = L^(-20 : ℝ) := by
    rw [← Real.rpow_natCast L 100, ← Real.rpow_add hL₀]
    norm_num
  have hSmall : L^(-120 : ℝ) ≤ L^(-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  calc
    _ = (3*(L^100*L^(-120 : ℝ)) + 6*L^(-120 : ℝ))*D := by dsimp only [d]; ring
    _ = (3*L^(-20 : ℝ) + 6*L^(-120 : ℝ))*D := by rw [hPower]
    _ ≤ (9*L^(-20 : ℝ))*D := mul_le_mul_of_nonneg_right (by linarith only [hSmall]) hD
    _ ≤ (L^(10 : ℝ)*L^(-20 : ℝ))*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) hD
    _ = _ := by rw [← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Dynamics.Radiation
