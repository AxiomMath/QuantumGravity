import QG.Scalar.Measurements.Laboratory.SourceEscape
import QG.Scalar.Measurements.Laboratory.ImageEscape
import QG.Scalar.Measurements.Laboratory.SwapEscape
import QG.Scalar.Measurements.Laboratory.MotionCells

/-! The closed projection from the upper spectral bins is exactly the
closed projection of the original dyads. Together the source and
physical image tests control the entire change of placement. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

theorem slot_sum : fieldCutLevelSum (Y.slotCut G) = fieldCutLevelSum Y.cut := by
  have e : (⨆ a, (Y.slotCut G a).range) = ⨆ j, (Y.cut j).range := by
    apply le_antisymm
    · refine iSup_le fun a => ?_
      exact (Y.source_below G a).trans (le_iSup (fun j => (Y.cut j).range) a.val.1)
    refine iSup_le fun j => ?_
    rintro _ ⟨v, rfl⟩
    change Y.cut j v ∈ ⨆ a, (Y.slotCut G a).range
    by_cases hj : Y.start ≤ j
    · have hSum : ∑ l ∈ (G j hj).cells, Y.part M j hj l v = Y.cut j v :=
        (Y.request j hj).sum_pieces (Y.cutStar j) M (G j hj) v
      rw [← hSum]
      exact Submodule.sum_mem _ fun l hl =>
        Submodule.mem_iSup_of_mem (⟨(j,l), hj, hl⟩ : Y.Slot G) ⟨v, rfl⟩
    · rw [show Y.cut j = 0 from dite_eq_right hj, zero_apply]
      exact Submodule.zero_mem _
  exact congrArg (fun S : Submodule ℂ completedHilbert.E => S.topologicalClosure.starProjection) e

theorem motion_escape :
    FieldCutAction (base c) (unitaryOp (H := completedHilbert) (Y.motion G) - (1 : Op completedHilbert)) := by
  apply (Y.motion_swap G).escape Y.source_escape
  rw [← Y.slot_sum G]
  exact Y.image_escape G

/-- The earlier placement is tested only on its own displacement. -/
theorem placed_escape {V₀ : Unitary completedHilbert completedHilbert}
    (old : FieldCutAction (base c) (unitaryOp V₀ - (1 : Op completedHilbert))) :
    FieldCutAction (base c) (unitaryOp (V₀.trans (Y.motion G)) - (1 : Op completedHilbert)) := by
  have e : unitaryOp (V₀.trans (Y.motion G)) - (1 : Op completedHilbert) =
      (unitaryOp (H := completedHilbert) (Y.motion G) - 1) * unitaryOp V₀ + (unitaryOp V₀ - 1) := by
    rw [sub_mul, one_mul, sub_add_sub_cancel]
    rfl
  rw [e]
  exact ((Y.motion_escape G).mul _).add old

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
