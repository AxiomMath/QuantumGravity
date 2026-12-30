import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Optimization of the one-degree radial Taylor comparison. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

/-- Hölder exponent obtained by balancing the node cost against the Taylor tail. -/
def areaRadialPropagationExponent : ℝ := Real.log 2 / Real.log 288

theorem areaRadialPropagationExponent_mem : areaRadialPropagationExponent ∈ Set.Ioo 0 1 := by
  have hD : 0 < Real.log (288 : ℝ) := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨div_pos h₂ hD, (div_lt_one₀ hD).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩

/-- Optimize the common degree for all comparisons, including zero observed norm. -/
theorem areaRadial_degreeBalance {L A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (hεA : ε ≤ A)
    (h : ∀ n : ℕ, L ≤ 2*((144 : ℝ)^(n+1)*ε + 2*A*(2 : ℝ)⁻¹^n)) :
    L ≤ 296 * A^(1-areaRadialPropagationExponent) * ε^areaRadialPropagationExponent := by
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD : 0 < Real.log (288 : ℝ) := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hε with rfl | hεp
  · have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    have hlim : Tendsto (fun n : ℕ => (4*A)*(2 : ℝ)⁻¹^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hPow (a := 4*A)
    have hL : L ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => by
      simpa only [mul_zero, zero_add, ← mul_assoc, show (2 : ℝ)*2 = 4 by norm_num] using h n)
    rwa [Real.zero_rpow areaRadialPropagationExponent_mem.1.ne', mul_zero]
  let ν := Real.log (A/ε)/Real.log 288
  let n := ⌊ν⌋₊
  have hν : 0 ≤ ν := div_nonneg (Real.log_nonneg ((one_le_div₀ hεp).mpr hεA)) hD.le
  have hn : (n : ℝ) ≤ ν := Nat.floor_le hν
  have hn' : ν < (n : ℝ)+1 := Nat.lt_floor_add_one ν
  have hlog : Real.log (144 : ℝ) + Real.log 2 = Real.log 288 := by
    rw [← Real.log_mul (by norm_num : (144 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hνLog : (Real.log 144 + Real.log 2)*ν = Real.log (A/ε) := by
    rw [hlog]
    unfold ν
    field_simp
  have hExp : Real.exp (Real.log 144*ν)*ε = A*Real.exp (-(Real.log 2*ν)) := by
    have h := congrArg Real.exp hνLog
    rw [add_mul, Real.exp_add, Real.exp_log (div_pos hA hεp)] at h
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (eq_div_iff (Real.exp_pos (Real.log 2*ν)).ne').2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using (eq_div_iff hεp.ne').mp h
  have hLarge : (144 : ℝ)^(n+1)*ε ≤ 144*(A*Real.exp (-(Real.log 2*ν))) := by
    rw [pow_succ' (144 : ℝ), mul_assoc, ← hExp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hε
    calc
      (144 : ℝ)^n = Real.exp (Real.log 144 * (n : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 144)]
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 144)))
  have hSmall : (2 : ℝ)⁻¹^n ≤ 2*Real.exp (-(Real.log 2*ν)) := by
    have hEq : (2 : ℝ)⁻¹^n = Real.exp (-(Real.log 2*(n : ℝ))) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_pow]
    rw [hEq]
    conv_rhs => arg 1; rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hn'.le h₂.le
    linarith only [hmul]
  have hPower : A*Real.exp (-(Real.log 2*ν)) =
      A^(1-areaRadialPropagationExponent)*ε^areaRadialPropagationExponent := by
    have he : -(Real.log 2*ν) = areaRadialPropagationExponent*(Real.log ε-Real.log A) := by
      unfold areaRadialPropagationExponent ν
      rw [Real.log_div hA.ne' hεp.ne']
      ring
    calc
      _ = Real.exp (Real.log A * (1-areaRadialPropagationExponent)
          + Real.log ε * areaRadialPropagationExponent) := by
        conv_lhs => arg 1; rw [← Real.exp_log hA]
        rw [← Real.exp_add, he]
        congr 1
        ring
      _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hA, ← Real.rpow_def_of_pos hεp]
  calc
    _ ≤ _ := h n
    _ ≤ 2*(144*(A*Real.exp (-(Real.log 2*ν))) +
        2*A*(2*Real.exp (-(Real.log 2*ν)))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hLarge (mul_le_mul_of_nonneg_left hSmall (by positivity))) (by norm_num)
    _ = 296 * (A * Real.exp (-(Real.log 2*ν))) := by ring
    _ = _ := by rw [hPower, mul_assoc]

end QG.Scalar.Laboratory
