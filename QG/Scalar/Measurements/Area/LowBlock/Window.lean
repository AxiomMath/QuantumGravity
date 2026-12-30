import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The fixed radial window for one scaled mixed shell. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.LowBlock

def radialWindow (x : ℝ) : ℝ :=
  Real.smoothTransition (8*(x-3/4))*Real.smoothTransition (8*(5/4-x))

theorem radialWindow_nonneg (x : ℝ) : 0 ≤ radialWindow x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem radialWindow_le_one (x : ℝ) : radialWindow x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem radialWindow_eq_zero_of_le {x : ℝ} (hx : x ≤ 3/4) : radialWindow x = 0 := by
  rw [radialWindow, Real.smoothTransition.zero_of_nonpos (by linarith : 8*(x-3/4) ≤ 0), zero_mul]

theorem radialWindow_eq_zero_of_ge {x : ℝ} (hx : 5/4 ≤ x) : radialWindow x = 0 := by
  rw [radialWindow, Real.smoothTransition.zero_of_nonpos (by linarith : 8*(5/4-x) ≤ 0), mul_zero]

theorem radialWindow_support : Function.support radialWindow ⊆ Set.Ioo (3/4 : ℝ) (5/4) := by
  intro x hx
  exact ⟨lt_of_not_ge fun h => hx (radialWindow_eq_zero_of_le h),
    lt_of_not_ge fun h => hx (radialWindow_eq_zero_of_ge h)⟩

theorem radialWindow_tsupport : tsupport radialWindow ⊆ Set.Icc (3/4 : ℝ) (5/4) :=
  closure_minimal (radialWindow_support.trans Set.Ioo_subset_Icc_self) isClosed_Icc

theorem radialWindow_plateau {x : ℝ} (hlo : 7/8 ≤ x) (hhi : x ≤ 9/8) : radialWindow x = 1 := by
  rw [radialWindow, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*(x-3/4)),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*(5/4-x)), one_mul]

theorem radialWindow_contDiff {n : ℕ∞} : ContDiff ℝ n radialWindow := by
  unfold radialWindow
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

end QG.Scalar.Measurements.Area.LowBlock
