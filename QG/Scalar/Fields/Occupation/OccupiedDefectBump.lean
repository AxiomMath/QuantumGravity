import QG.Scalar.Fields.Occupation.OccupiedCubicAssembly
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! The normalized momentum-defect bump for the occupied cubic. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel

private def rawDefectBump (k : Space3) : ℝ :=
  Real.smoothTransition (1 - ‖k‖ ^ 2)

private theorem rawDefectBump_smooth : ContDiff ℝ ∞ rawDefectBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem rawDefectBump_support :
    Function.support rawDefectBump = Metric.ball (0 : Space3) 1 := by
  ext k
  simp only [Function.mem_support, rawDefectBump, ne_eq,
    Real.smoothTransition.zero_iff_nonpos, not_le, sub_pos, mem_ball_zero_iff]
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg k) (zero_le_one : (0 : ℝ) ≤ 1))

private theorem rawDefectBump_mass_pos : 0 < ∫ k, rawDefectBump k := by
  have hCompact : HasCompactSupport rawDefectBump := by
    rw [HasCompactSupport, tsupport, rawDefectBump_support,
      closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact isCompact_closedBall _ _
  rw [integral_pos_iff_support_of_nonneg (f := rawDefectBump) (μ := volume)
    (fun _ => Real.smoothTransition.nonneg _)
    (rawDefectBump_smooth.continuous.integrable_of_hasCompactSupport hCompact),
    rawDefectBump_support]
  exact Metric.measure_ball_pos volume _ zero_lt_one

/-- The same nonnegative radial bump of unit integral fixes all occupied
shells before the defect is rescaled to `anchorDefectRadius σ`. -/
def occupiedCubicDefectBump : CubicDefectBump where
  toFun k := rawDefectBump k / ∫ p, rawDefectBump p
  smooth := rawDefectBump_smooth.div_const _
  radial := by
    intro k l h
    simp only [rawDefectBump, h]
  nonneg k := div_nonneg (Real.smoothTransition.nonneg _) rawDefectBump_mass_pos.le
  support := by
    intro k hk
    rw [← rawDefectBump_support]
    intro h
    change rawDefectBump k / (∫ p, rawDefectBump p) ≠ 0 at hk
    exact hk (by rw [h, zero_div])
  integral := by
    simp only [div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ rawDefectBump_mass_pos.ne'
  bound := 1 / ∫ p, rawDefectBump p
  le_bound k := div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) rawDefectBump_mass_pos.le

end QG.Scalar.Fields.OccupiedSandwich
