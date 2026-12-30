import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The size and eventual growth of the localized taper factors. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open Canonical.CellRegion Scattering

set_option autoImplicit false

/-- The maximum polynomial weight allowed by the enlarged taper support. -/
def newtonTaperPrice (j : ℕ) : ℝ := (1 + (2 * bandScale j ^ 16) ^ 2) ^ 2

/-- The localized taper keeps the weighted symbol within its support bound. -/
theorem newton_taper_price (j : ℕ) : 1 ≤ newtonTaperPrice j ∧
    ∀ w : ℝ, |(1 + w ^ 2) ^ 2 * trialPrimeTheta j w ^ 2| ≤ newtonTaperPrice j := by
  have hPrice : 1 ≤ newtonTaperPrice j :=
    one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hPrice, fun w => ?_⟩
  by_cases hw : trialPrimeTheta j w = 0
  · rw [hw, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, abs_zero]
    exact zero_le_one.trans hPrice
  · have hSupport := trialPrimeTheta_support j (subset_closure hw)
    have hwNonneg := (by positivity : 0 ≤ Real.exp (-(j : ℝ) ^ 4) / 2).trans hSupport.1.le
    have hTheta := trialPrimeTheta_range j w
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 + w ^ 2) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (by
        simpa only [one_pow] using pow_le_pow_left₀ hTheta.1 hTheta.2 2)
      _ ≤ newtonTaperPrice j :=
        pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (pow_le_pow_left₀ hwNonneg hSupport.2.le 2)) 2

/-- The taper price and reciprocal ramp width each grow below every positive
power of the observation scale under the exponential stage bound. -/
theorem newton_taper_subpower {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, Real.exp ((j : ℝ) ^ 4) ≤ B * L →
      newtonTaperPrice j ≤ L ^ δ ∧ 1 + (trialProfiles.epsilon j)⁻¹ ≤ L ^ δ := by
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  let C := max (25 * Real.exp (64 * (64 / a))) (17 * (1 + a⁻¹))
  have hC : 0 ≤ C := (by positivity : 0 ≤ 25 * Real.exp (64 * (64 / a))).trans (le_max_left _ _)
  have hTop := tendsto_rpow_atTop ha
  filter_upwards [eventually_ge_atTop (1 : ℝ), hTop.eventually_ge_atTop (C * B ^ a)]
    with L hL hLarge
  intro j hj
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hjNonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hPowers : (j : ℝ) ^ (3 / 4 : ℝ) ≤ j ∧ (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := by
    cases j with
    | zero => norm_num [Real.zero_rpow]
    | succ j =>
      have hOne : 1 ≤ (j.succ : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      exact ⟨(Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _), pow_le_pow_right₀ hOne (by decide)⟩
  have hLinear : 64 * (j : ℝ) ≤ 64 * (64 / a) + a * (j : ℝ) ^ 4 := by
    by_cases hSmall : (j : ℝ) ≤ 64 / a
    · exact (mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hStage : 64 ≤ a * (j : ℝ) := by
        simpa only [mul_comm (j : ℝ) a] using (div_le_iff₀ ha).mp (le_of_not_ge hSmall)
      calc
        _ ≤ (a * (j : ℝ)) * j := mul_le_mul_of_nonneg_right hStage hjNonneg
        _ = a * (j : ℝ) ^ 2 := by ring
        _ ≤ a * (j : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hPowers.2 ha.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hBand : 1 ≤ bandScale j := Real.one_le_exp (Real.rpow_nonneg hjNonneg _)
  have hTaper : newtonTaperPrice j ≤ C * Real.exp (a * (j : ℝ) ^ 4) := calc
    _ ≤ (5 * bandScale j ^ 32) ^ 2 := by
      unfold newtonTaperPrice
      apply pow_le_pow_left₀ (by positivity) _ 2
      have hOne : 1 ≤ bandScale j ^ 32 := one_le_pow₀ hBand
      rw [mul_pow, ← pow_mul]
      norm_num
      linarith only [hOne]
    _ = 25 * bandScale j ^ 64 := by rw [mul_pow, ← pow_mul]; norm_num
    _ = 25 * Real.exp (64 * (j : ℝ) ^ (3 / 4 : ℝ)) := by
      norm_num only [bandScale, ← Real.exp_nat_mul, Nat.cast_ofNat]
    _ ≤ 25 * Real.exp (64 * (64 / a) + a * (j : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hPowers.1 (by norm_num)).trans hLinear))
        (by norm_num)
    _ = (25 * Real.exp (64 * (64 / a))) * Real.exp (a * (j : ℝ) ^ 4) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hExpOne : 1 ≤ Real.exp (a * (j : ℝ) ^ 4) := Real.one_le_exp (by positivity)
  have hExpPoly : (j : ℝ) ^ 4 ≤ a⁻¹ * Real.exp (a * (j : ℝ) ^ 4) := calc
    _ = a⁻¹ * (a * (j : ℝ) ^ 4) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (inv_nonneg.mpr ha.le)
  have hWidth : 1 + (trialProfiles.epsilon j)⁻¹ ≤ C * Real.exp (a * (j : ℝ) ^ 4) := calc
    _ ≤ 17 * (1 + (j : ℝ) ^ 4) := by
      change 1 + ((8 * (1 + (j : ℝ)) ^ 2)⁻¹)⁻¹ ≤ _
      rw [inv_inv]
      nlinarith only [sq_nonneg ((j : ℝ) - 1), hPowers.2, pow_nonneg hjNonneg 4]
    _ ≤ 17 * (Real.exp (a * (j : ℝ) ^ 4) + a⁻¹ * Real.exp (a * (j : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left (add_le_add hExpOne hExpPoly) (by norm_num)
    _ = (17 * (1 + a⁻¹)) * Real.exp (a * (j : ℝ) ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hScale : Real.exp (a * (j : ℝ) ^ 4) ≤ B ^ a * L ^ a := calc
    _ = (Real.exp ((j : ℝ) ^ 4)) ^ a := by rw [mul_comm a, Real.exp_mul]
    _ ≤ (B * L) ^ a := Real.rpow_le_rpow (Real.exp_pos _).le hj ha.le
    _ = _ := Real.mul_rpow hB.le hLpos.le
  have hAbsorb : C * Real.exp (a * (j : ℝ) ^ 4) ≤ L ^ δ := calc
    _ ≤ C * (B ^ a * L ^ a) := mul_le_mul_of_nonneg_left hScale hC
    _ = (C * B ^ a) * L ^ a := by rw [mul_assoc]
    _ ≤ L ^ a * L ^ a := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hLpos.le _)
    _ = _ := by rw [← Real.rpow_add hLpos, show a + a = δ by dsimp only [a]; ring]
  exact ⟨hTaper.trans hAbsorb, hWidth.trans hAbsorb⟩

end QG.Scalar.Fields
