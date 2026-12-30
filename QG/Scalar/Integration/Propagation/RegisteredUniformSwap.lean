import QG.Scalar.Scattering.UpperClock.Operators.CellSwapPowers

/-! A common joint graph bound for every upper source–active swap. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Spectral Scattering
open Canonical LogMass RadialDelay UpperClock
open private swapCountConstant swapCountSupport swap_eq_inverse
  from QG.Scalar.Scattering.UpperClock.Operators.CellSwapPowers
open private countGraph_of_jointSupport from QG.Scalar.Scattering.UpperClock.Calibration.FittedJointPowers
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- The source–active swap equals its inverse. A single constant at each
natural order works for the number and energy graphs of every upper frame. -/
theorem uniform_swap_graphs (x : Realized c) (M : UpperMesh) (r : ℕ) :
    ∃ B > (0 : ℝ), ∀ {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
      (R : UpperClock.Data d V), R.frame.swap.symm = R.frame.swap ∧
      ∀ v n e, Graph (x.F.number.power ((12 * r : ℕ) : ℝ)) v n →
        Graph (x.F.energy.power ((12 * r : ℕ) : ℝ)) v e →
        ∃ a b, Graph (x.F.number.power r) (R.frame.swap v) a ∧
          Graph (x.F.energy.power r) (R.frame.swap v) b ∧
          ‖a‖ + ‖b‖ ≤ B * (‖n‖ + ‖e‖) := by
  by_cases hr : r = 0
  · subst r
    refine ⟨1, zero_lt_one, fun R => ⟨swap_eq_inverse R.frame, ?_⟩⟩
    intro v n e hn he
    simp only [Nat.mul_zero, Nat.cast_zero] at hn he ⊢
    refine ⟨R.frame.swap v, R.frame.swap v, (powerZero _ _ _).mpr rfl,
      (powerZero _ _ _).mpr rfl, ?_⟩
    rw [← (powerZero _ _ _).mp hn, ← (powerZero _ _ _).mp he,
      R.frame.swap.norm_map, one_mul]
  · let p : ℝ := r
    have hp : 0 < p := by
      change 0 < (r : ℝ)
      exact_mod_cast Nat.pos_of_ne_zero hr
    let K := swapCountConstant c
    have hK : 0 ≤ K := by unfold K swapCountConstant; positivity
    let Cn := (K + 2) ^ p
    let Ce := (1 + 2 : ℝ) ^ p
    have hnPos : 0 < Cn := Real.rpow_pos_of_pos (by linarith only [hK]) p
    have hePos : 0 < Ce := Real.rpow_pos_of_pos (by norm_num) p
    refine ⟨Cn + Ce, add_pos hnPos hePos, fun R => ⟨swap_eq_inverse R.frame, ?_⟩⟩
    intro v n e hn he
    have hn' : Graph (x.F.number.power (12 * p)) v n := by
      simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using hn
    have he' : Graph (x.F.energy.power (12 * p)) v e := by
      simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using he
    have hEnergy := boundedEnergy_of_upperCells R.frame.swap
      (fun j => (R.frame.cells j).2.2.2) (fun w => (R.below w).2.1)
    obtain ⟨a, ha, haNorm⟩ := countGraph_of_jointSupport R.frame.swap (k := 12)
      (by decide) hK (swapCountSupport R) hp hn' he'
    obtain ⟨w, hw, hwNorm⟩ := powerMono (fockEnergy_nonnegative x.F)
      (show p ≤ 12 * p by linarith only [hp]) he'
    obtain ⟨b, hb, hbNorm⟩ := graphBound_of_boundedEnergy R.frame.swap
      (by norm_num : (1 : ℝ) ≤ 2) hEnergy p hp hw
    refine ⟨a, b, ha, hb, ?_⟩
    change ‖a‖ ≤ Cn * (‖n‖ + ‖e‖) at haNorm
    change ‖b‖ ≤ Ce * ‖w‖ at hbNorm
    rw [add_mul]
    exact add_le_add haNorm (hbNorm.trans (mul_le_mul_of_nonneg_left
      (hwNorm.trans (le_add_of_nonneg_left (norm_nonneg n))) hePos.le))

end QG.Scalar.Integration
