import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellConversion

noncomputable section

open Filter
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Canonical.BodyPlacement
open QG.Scalar.Fields
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredSplitting

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- The high-leg count and the low-frequency cap bound the clipped square
of every eligible column in the incident conversion window. -/
theorem conversion_square_exclusion (c : Constants) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n),
      (freeTotal c.hbar k).1 ≤ K*d →
      d^(17/20 : ℝ) < (clippedSquare c.hbar).value n k →
      ∀ j, r j/4 ≤ Body.energy c k → Body.energy c k ≤ 4*r j →
        ∀ price, ¬ eligible c (r j) price k := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let D := 4*K/c.mass
  have hD : 0 < D := div_pos (mul_pos (by norm_num) hK) hm
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    shell_impulse_eventual_rpow_le (A := (2*c.hbar)^2 * D^(1/32 : ℝ))
      (B := 1/2) (p := 1/32) (q := 17/20) (by norm_num) (by norm_num),
    shell_impulse_eventual_rpow_le (A := 4*c.mass^2 * D^(1/2 : ℝ))
      (B := 1/2) (p := 1/2) (q := 17/20) (by norm_num) (by norm_num)]
    with d hd hHighRate hLowRate
  intro n k hEnergy hSquare j hLo hHi price hGate
  have hr : 0 < r j := by unfold r; positivity
  have hBody : c.mass * Body.energy c k ≤ K*d :=
    (shell_impulse_physical_energy c k).symm.trans_le hEnergy
  have hR : r j ≤ D*d := by
    have hLo' : r j ≤ 4*Body.energy c k := by linarith only [hLo]
    have hR' : r j ≤ (4*(K*d))/c.mass := (le_div_iff₀ hm).mpr (by
      calc
        r j*c.mass ≤ (4*Body.energy c k)*c.mass := mul_le_mul_of_nonneg_right hLo' hm.le
        _ = 4*(c.mass*Body.energy c k) := by ring
        _ ≤ 4*(K*d) := mul_le_mul_of_nonneg_left hBody (by norm_num))
    simpa only [D, div_mul_eq_mul_div, mul_assoc] using hR'
  have hUnits (q : Space3) : c.mass * frequency c q = c.hbar * ‖q‖ := by
    simpa only [Body.energy, freeTotal_time, Fin.sum_univ_one] using
      (shell_impulse_physical_energy c (n := 1) (fun _ => q)).symm
  let H (i : Fin n) : ℝ := if (r j)^(-(1/8) : ℝ) ≤ frequency c (k i) then 1 else 0
  let L := c.mass*(r j)^(-(1/2) : ℝ)
  have hL : 0 ≤ L := mul_nonneg hm.le (Real.rpow_nonneg hr.le _)
  have hLeg (i : Fin n) :
      clippedSquareLeg c.hbar (k i) ≤ (2*c.hbar)^2 * H i + L*(c.hbar*‖k i‖) := by
    have he : 0 ≤ c.hbar * ‖k i‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    by_cases hHigh : (r j)^(-(1/8) : ℝ) ≤ frequency c (k i)
    · rw [show H i = 1 from ite_eq_left hHigh, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hL he))
      unfold clippedSquareLeg
      split
      · rename_i hi
        exact pow_le_pow_left₀ he
          ((mul_le_mul_of_nonneg_left hi c.quantum.le).trans_eq (mul_comm _ _)) 2
      · exact sq_nonneg _
    · have hLow := (hGate.2.2.2.2 i).resolve_right hHigh
      rw [show H i = 0 from ite_eq_right hHigh, mul_zero, zero_add]
      unfold clippedSquareLeg
      split
      · rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by
          rw [← hUnits]
          exact mul_le_mul_of_nonneg_left hLow hm.le) he
      · exact mul_nonneg hL he
  have hSum :
      (clippedSquare c.hbar).value n k ≤
        (2*c.hbar)^2 * (highLegCount c (r j)).value n k + L*(freeTotal c.hbar k).1 := by
    rw [highLegCount_value, freeTotal_time, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    change (∑ i, clippedSquareLeg c.hbar (k i)) ≤ _
    exact Finset.sum_le_sum fun i _ => hLeg i
  have hHigh : (2*c.hbar)^2 * (highLegCount c (r j)).value n k ≤
      (1/2)*d^(17/20 : ℝ) := by
    calc
      _ ≤ (2*c.hbar)^2 * (r j)^(1/32 : ℝ) :=
        mul_le_mul_of_nonneg_left hGate.2.2.1 (sq_nonneg _)
      _ ≤ (2*c.hbar)^2 * (D*d)^(1/32 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hR (by norm_num)) (sq_nonneg _)
      _ = ((2*c.hbar)^2 * D^(1/32 : ℝ))*d^(1/32 : ℝ) := by
        rw [Real.mul_rpow hD.le hd.le, mul_assoc]
      _ ≤ _ := hHighRate
  have hPow : (r j)^(-(1/2) : ℝ) * r j = (r j)^(1/2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (r j)]
    rw [← Real.rpow_add hr]
    congr 1
    norm_num
  have hLow : L*(freeTotal c.hbar k).1 ≤ (1/2)*d^(17/20 : ℝ) := by
    rw [shell_impulse_physical_energy]
    calc
      _ ≤ L*(c.mass*(4*r j)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHi hm.le) hL
      _ = (4*c.mass^2)*((r j)^(-(1/2) : ℝ)*r j) := by unfold L; ring
      _ = 4*c.mass^2*(r j)^(1/2 : ℝ) := by rw [hPow]
      _ ≤ 4*c.mass^2*(D*d)^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hR (by norm_num)) (by positivity)
      _ = (4*c.mass^2*D^(1/2 : ℝ))*d^(1/2 : ℝ) := by
        rw [Real.mul_rpow hD.le hd.le]
        ring
      _ ≤ _ := hLowRate
  linarith only [hSquare, hSum, hHigh, hLow]

end QG.Scalar.Dynamics.Radiation
