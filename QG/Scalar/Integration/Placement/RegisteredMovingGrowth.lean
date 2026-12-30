import QG.Scalar.Integration.Placement.RegisteredVacancyGrowth
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPreGraph

/-! Both price scales of the occupied completion before registration.
The old head and all its copies are at r^(5/3), the late ones at r. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel ScalarModel.BH QG.Scalar.Binding QG.Scalar.Binding.MovingShiftGraph
open QG.Scalar.Binding.MovingVacancyGeometry (oldStrip lateStrip)
open QG.Scalar.Binding.MovingPhysicalLevels (head_eq reads)
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private scales from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}

private theorem moving_head (D : MovingCompletion.Data x.H)
    (old : HeadBand x (fun j v => D.old.level 0 j v) oldWeight)
    (late : HeadBand x (fun j v => D.late.level 0 j v) r) :
    CutGrowth x.F.energy D.head 1 ∧ CutGrowth x.F.energy D.head.adjoint (5/3) := by
  have hm : 0 < c.mass := mass_pos
  have ha := mul_pos hm (lt_min old.lower_pos late.lower_pos)
  have hb := mul_pos hm (old.lower_pos.trans_le
    (old.lower_le_upper.trans (le_max_left old.upper late.upper)))
  refine paired x.F.energy D.head D.image D.project (MovingCompletion.completion D).headFixed
    (D.old.level 0) (fun j => ⟨(D.old.projection 0 j).2, (D.old.projection 0 j).1⟩)
    D.oldSum ha hb.le ?_
  intro j
  have hr := zero_le_one.trans (r_one_le j)
  have hW := hr.trans (scales j).1
  refine Or.inr ⟨r j, hr, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    exact widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      ((mul_le_mul_of_nonneg_left (scales j).1 ha.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le) hW))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le) hW))
      (old.fixes j v)
  · rw [← D.onBlock]
    apply ContinuousLinearMap.ext
    intro v
    exact widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le) hr)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le) hr))
      (late.fixes j (D.head v))

theorem moving (D : MovingPhysicalInstallation.Data p P Q lower)
    (old : HeadBand x (fun j v => P j v) oldWeight)
    (late : HeadBand x (fun j v => Q j v) r) :
    CompletionGrowth x.F.energy (MovingCompletion.completion D.completion) := by
  let hOld : HeadBand x (fun j v => D.old.level 0 j v) oldWeight :=
    ⟨old.lower, old.upper, old.lower_pos, old.lower_le_upper, fun j v => by
      rw [head_eq p .old lower D.oldHeads D.oldApart]
      exact old.fixes j v⟩
  let hLate : HeadBand x (fun j v => D.late.level 0 j v) r :=
    ⟨late.lower, late.upper, late.lower_pos, late.lower_le_upper, fun j v => by
      rw [head_eq p .late lower D.lateHeads D.lateApart]
      exact late.fixes j v⟩
  obtain ⟨hv, hva⟩ := moving_head D.completion hOld hLate
  obtain ⟨lo, hi, hlo, _, hw⟩ := MovingVacancyGeometry.weights p
  have hr (j : ℕ) := zero_le_one.trans (r_one_le j)
  refine ⟨hv, hva, ?_, ?_⟩
  · exact vacancy_shifts D.old (fun j => (hr j).trans (scales j).1) hOld (oldStrip p)
      (fun j k v => ⟨MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (.oldCopy j k),
        reads p .old lower D.oldHeads D.oldApart j k v⟩) (hi := hi) hlo
      (fun j => Or.inr ⟨(hw j).1, (hw j).2.1⟩)
  · exact vacancy_shifts D.late hr hLate lateStrip
      (fun j k v => ⟨MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (.lateCopy j k),
        reads p .late lower D.lateHeads D.lateApart j k v⟩) (hi := hi) hlo
      (fun j => Or.inr (hw j).2.2)

end QG.Scalar.Integration.CutGrowth
