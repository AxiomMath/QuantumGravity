import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single step size for the two signs on an incident dyad.
The resolution before division is chosen after the length power. -/

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

theorem response_secant_scale {A L C B q P : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hLen : P ≠ 0 → L ≤ A^q) :
    ∃ τ > (0:ℝ), τ*L ≤ L⁻¹ ∧
      τ * (C*L^(3:ℝ)*(A^(10:ℝ)*P)) + 2*(B*A^(-(34+3*q))*P)/τ ≤
        (C+2*B)*A^(-(12:ℝ))*P := by
  have hAp := zero_lt_one.trans_le hA
  have hLp := zero_lt_one.trans_le hL
  let τ := A^(-(22:ℝ))/L^(3:ℝ)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  refine ⟨τ,hτ,?_,?_⟩
  · have hA₁ : A^(-(22:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
    have hL₂ : L*L ≤ L^(3:ℝ) := by
      rw [← sq,← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    rw [← one_div, le_div_iff₀ hLp, mul_assoc]
    dsimp only [τ]
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hA₁).trans hL₂
  · have hFirst : τ * (C*L^(3:ℝ)*(A^(10:ℝ)*P)) = C*A^(-(12:ℝ))*P := by
      have he : A^(-(22:ℝ))*A^(10:ℝ) = A^(-(12:ℝ)) := by
        rw [← Real.rpow_add hAp]
        norm_num
      rw [← he]
      dsimp only [τ]
      field_simp
    rw [hFirst,add_mul C,add_mul]
    refine add_le_add le_rfl ?_
    by_cases h : P = 0
    · rw [h,mul_zero,mul_zero,zero_div,mul_zero]
    have hPow : L^(3:ℝ) ≤ A^(3*q) := by
      simpa only [← Real.rpow_mul hAp.le,mul_comm q (3:ℝ)] using
        Real.rpow_le_rpow hLp.le (hLen h) (by norm_num : (0:ℝ) ≤ 3)
    calc
      _ = (2*B*A^(-(34+3*q))*P/A^(-(22:ℝ))) * L^(3:ℝ) := by
        dsimp only [τ]
        rw [div_div_eq_mul_div]
        ring
      _ ≤ (2*B*A^(-(34+3*q))*P/A^(-(22:ℝ))) * A^(3*q) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by
        have he : A^(-(34+3*q)) * A^(3*q) / A^(-(22:ℝ)) = A^(-(12:ℝ)) := by
          rw [← Real.rpow_add hAp,← Real.rpow_sub hAp]
          ring_nf
        rw [← he]
        ring

end QG.Scalar.Dynamics.Radiation
