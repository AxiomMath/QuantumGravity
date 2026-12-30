import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnitary

/-! Both inverse pieces on the full late head, before selecting the clock
rotation and emission. The scalar read uses exactly the same reserve
as the two physical shifts, including on the localized marked table. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedColumn.Reserve

open MovingVacancyGeometry (defectReference oldStrip lateStrip)
open OccupiedSynthesis (E)
open OccupiedBlocks (oldProjector)
open OccupiedReserve (marked)
open Canonical.EmissionCovariance (Data)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)
    (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Data (x := x) (Q j))
    (hLate : MovingPhysicalLevels.HeadVacancyOrthogonal (x := x) p .late (defectReference p) Q)

local notation "V" => column D A hA H
local notation "U" => occupy D A hA H hCov hQ hLate
local notation "bank" => MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p)

/-- Conjugating the entire late projection gives the old projection. -/
theorem old_projection (j : ℕ) (v : x.H.E) :
    oldProjector (V) j v = (U).symm (Q j ((U) v)) := by
  have ha : (V j).second.adjoint v = Q j ((U) v) := by
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, ← inverse D A hA H hCov hQ hLate,
      ← (U).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      ← adjoint_inner_right, (H.project j).1.adjoint_eq]
  change (V j).second ((V j).second.adjoint v) = _
  rw [ha, ← inverse D A hA H hCov hQ hLate]
  exact congrArg (U).symm (DFunLike.congr_fun (H.project j).2 ((U) v))

theorem inverse_defect (j : ℕ) (v : x.H.E) :
    (1 - D.fixed.moving : Op x.H) ((U).symm (Q j v)) =
      OccupiedBank.reserve p H j ((V j).root v) := by
  rw [inverse]
  change (V j).second v - D.fixed.moving ((V j).second v) = _
  rw [(separate D A hA H j v).2, split, add_sub_cancel_left]

theorem defect_read (j : ℕ) (v : x.H.E) :
    (bank (.defect j)).reads ((1 - D.fixed.moving : Op x.H) ((U).symm (Q j v))) := by
  rw [inverse_defect]
  exact OccupiedBank.reads p H j _

/-- The sum in the selected radix is on the original localized isometry,
with the complete multiplicity coordinates retained. -/
theorem marked_moving_sum {S : PrivateSchedule.Schedule x p τ} (T : PrivateBinding.Table S n)
    (j : ℕ) (v : x.H.E) :
    HasSum (fun a : Cell => if a.dyad = j then
      PrivateMovingRows.attachment T.schedule a (OccupiedReserve.reindex T a (A a (Q j v))) else 0)
      (T.fixed.moving ((occupy (marked T) A hA H hCov hQ hLate).symm (Q j v))) :=
  moving_sum (marked T) A hA H hCov hQ hLate j v

end QG.Scalar.Binding.OccupiedColumn.Reserve
