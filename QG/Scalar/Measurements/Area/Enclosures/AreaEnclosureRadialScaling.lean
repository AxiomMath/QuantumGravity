import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRadialIntervals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Retain the exact radial measure under the manuscript's scaling. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplying the profile by the positive scale exactly compensates
the change of radial coordinates in the weighted norm. -/
theorem areaRadialNorm_dilation (f : ℝ → E) {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    areaRadialNorm (fun x => r • f (r*x)) a b = areaRadialNorm f (r*a) (r*b) := by
  unfold areaRadialNorm
  congr 1
  simp_rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hr.le)]
  calc
    _ = ∫ x in a..b, r * (|r*x| * ‖f (r*x)‖^2) := by
      apply intervalIntegral.integral_congr
      intro x _
      change |x| * ‖r • f (r*x)‖^2 = r * (|r*x| * ‖f (r*x)‖^2)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, mul_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul]
      exact intervalIntegral.smul_integral_comp_mul_left (fun x => |x| * ‖f x‖^2) r

end QG.Scalar.Laboratory
