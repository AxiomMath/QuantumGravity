import QG.Scalar.Integration.Placement.RegisteredCompletionGrowth
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

/-! The head and its vacancy copies at their common kinetic scale.
An empty label needs no estimate on the width of its nominal strip. -/

noncomputable section

open Set MeasureTheory
namespace QG.Scalar.Integration.CutGrowth

open ScalarModel ScalarModel.BH Canonical.BindingRanges QG.Scalar.Binding.MovingShiftGraph
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

theorem vacancy_shifts (S : QG.Scalar.Binding.ShiftLevels x.H ℕ) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (head : HeadBand x (fun j v => S.level 0 j v) w)
    (strip : ℕ → ℕ)
    (copies : ∀ j d v, ∃ V : Vacancy x (stripWindow (strip j)), V.reads (S.level (d+1) j v))
    {lo hi : ℝ} (hlo : 0 < lo)
    (weights : ∀ j, (∀ d, S.level d j = 0) ∨
      lo * w j ≤ strip j ∧ (strip j : ℝ) + 1 ≤ hi * w j) :
    ShiftGrowth x.F.energy S.shift := by
  have hm : 0 < c.mass := mass_pos
  have ha := mul_pos hm (lt_min head.lower_pos hlo)
  have hb := mul_pos hm (head.lower_pos.trans_le
    (head.lower_le_upper.trans (le_max_left head.upper hi)))
  refine linear_shifts S x.F.energy ha hb.le w hw ?_
  intro j d v
  cases d with
  | zero =>
    exact widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le) (hw j))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le) (hw j)))
      (head.fixes j v)
  | succ d =>
    rcases weights j with he | hs
    · rw [he, zero_apply, map_zero]
    obtain ⟨V, hV⟩ := copies j d v
    refine QG.Scalar.Binding.PhysicalBindingShiftGraph.vacancy_fixes_energy V measurableSet_Icc ?_ hV
    intro e he
    rw [mul_assoc, mul_assoc c.mass (max _ _)]
    exact ⟨mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hw j)).trans (hs.1.trans he.1)) hm.le,
      mul_le_mul_of_nonneg_left
        (he.2.le.trans (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw j)))) hm.le⟩

end QG.Scalar.Integration.CutGrowth
