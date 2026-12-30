import QG.Scalar.Dynamics.Radiation.Shares.BroadCuts

/-! A strict square-frequency bound in the low total-energy window. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open Scattering.RadialRegistration (base)
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false

/-- The total energy controls the low-leg square sum, and the high-leg
energy and per-leg cap control the high-leg square sum. -/
theorem broad_low_square (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {R : ℝ}, R ≤ l^(41/100 : ℝ) →
      ∀ {z : completedHilbert.E}, RareReturnLegCap (base c) (l^(-(57/100) : ℝ)) z →
      BroadHighCap (base c) (l^(1/100 : ℝ)/l) (l^(1/100 : ℝ)*R/l) z →
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
        Canonical.RadialDelay.energy c k ≤ l^(2/3 : ℝ) →
        (∑ i, frequency c (k i)^2) < l^(-1/4 : ℝ) := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hMassSq := pow_pos hMass 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).eventually_gt_atTop
      ((c.mass+1)/c.mass^2)] with l hl hLarge
  have hl₀ := zero_lt_one.trans_le hl
  intro R hR z hLeg hHigh m
  filter_upwards [hLeg m, hHigh m] with k hkLeg hkHigh hWave hEnergy
  let e (i : Fin m) := c.hbar * ‖k i‖
  let a := l^(1/100 : ℝ)/l
  let b := l^(-(57/100) : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hLegBound (i : Fin m) : e i ≤ b :=
    le_of_not_gt fun hi => hWave (hkLeg ⟨i, hi⟩)
  have hHighBound : (∑ i, if a < e i then e i else 0) ≤ l^(1/100 : ℝ)*R/l := by
    obtain ⟨σ, hσ⟩ : ∃ σ, completedSectors.wave m z k σ ≠ 0 := by
      by_contra! h
      exact hWave (funext h)
    exact hkHigh σ hσ
  have hTotal : (∑ i, e i) ≤ c.mass*l^(2/3 : ℝ) := by
    rw [Canonical.RadialDelay.energy, div_le_iff₀ hMass, freeTotal_time, mul_comm] at hEnergy
    exact hEnergy
  have hPoint (i : Fin m) : e i ^ 2 ≤ a * e i + b * (if a < e i then e i else 0) := by
    have he : 0 ≤ e i := mul_nonneg c.quantum.le (norm_nonneg _)
    by_cases hi : a < e i
    · rw [ite_eq_left hi, pow_two]
      exact (mul_le_mul_of_nonneg_right (hLegBound i) he).trans
        (le_add_of_nonneg_left (mul_nonneg ha he))
    · rw [ite_eq_right hi, mul_zero, add_zero, pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) he
  have hLowPrice : a * (c.mass*l^(2/3 : ℝ)) ≤ c.mass*l^(-3/10 : ℝ) := calc
    _ = c.mass*l^(-97/300 : ℝ) := by
      rw [mul_left_comm]
      dsimp only [a]
      rw [← Real.rpow_sub_one hl₀.ne', ← Real.rpow_add hl₀]
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) hMass.le
  have hHighPrice : b * (l^(1/100 : ℝ)*R/l) ≤ l^(-3/10 : ℝ) := calc
    _ ≤ b * (l^(1/100 : ℝ)*l^(41/100 : ℝ)/l) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hl₀.le _)) hl₀.le)
        (Real.rpow_nonneg hl₀.le _)
    _ = l^(-23/20 : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_add hl₀, ← Real.rpow_sub_one hl₀.ne', ← Real.rpow_add hl₀]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  apply (mul_lt_mul_iff_of_pos_left hMassSq).mp
  calc
    c.mass^2 * (∑ i, frequency c (k i)^2) = ∑ i, e i^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← mul_pow, mass_mul_frequency]
    _ ≤ ∑ i, (a * e i + b * (if a < e i then e i else 0)) :=
      Finset.sum_le_sum fun i _ => hPoint i
    _ = a * (∑ i, e i) + b * (∑ i, if a < e i then e i else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ c.mass*l^(-3/10 : ℝ) + l^(-3/10 : ℝ) :=
      add_le_add ((mul_le_mul_of_nonneg_left hTotal ha).trans hLowPrice)
        ((mul_le_mul_of_nonneg_left hHighBound (Real.rpow_nonneg hl₀.le _)).trans hHighPrice)
    _ = (c.mass+1)*l^(-3/10 : ℝ) := by rw [add_mul, one_mul]
    _ < (l^(1/20 : ℝ)*c.mass^2)*l^(-3/10 : ℝ) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hMassSq).mp hLarge) (Real.rpow_pos_of_pos hl₀ _)
    _ = c.mass^2*l^(-1/4 : ℝ) := by
      rw [mul_comm (l^(1/20 : ℝ)), mul_assoc, ← Real.rpow_add hl₀]
      congr 1
      norm_num

end QG.Scalar.Dynamics.Radiation
