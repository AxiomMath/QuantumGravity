import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBank
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCovariance
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFixedSeparation

/-! Volume V, the old occupied column on one whole late head. We synthesize
its moving part in the original cells and insert the positive defect into
the independent scalar patch of ordinary price κ_h^(-8/3) r^(5/3) / 25. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Canonical.MovingProduct (Cell)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedColumn.Reserve

open MovingVacancyGeometry (defectReference oldStrip lateStrip recoilRadius)
open OccupiedSynthesis (E)
open OccupiedSynthesis.Reserve (good good_hasSum good_moving good_mem_source)
open OccupiedBank (reads)
open Canonical.EmissionCovariance (Data)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
  (A : ∀ a : Cell, Between x.H (E c n a))
  (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
  {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

local notation "M₀" => D.fixed.moving
local notation "bank" => MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p)

private theorem reserve_good_vacancy {W : Set ℝ} (V : Vacancy x W) {e : x.H.E}
    (he : V.reads e) (j : ℕ) (v : x.H.E) :
    ⟪good D A hA j v, e⟫_ℂ = 0 := by
  have hM : (M₀).adjoint = M₀ := D.fixed.project.1.star_eq
  calc
    _ = ⟪M₀ (good D A hA j v), e⟫_ℂ := by rw [good_moving]
    _ = 0 := by
      rw [← adjoint_inner_right, hM, MovingFixedSeparation.moving_vacancy_zero D V he,
        inner_zero_right]

/-- The physical good map is applied after restricting to the late
source. Its complementary embedding has the same initial projection. -/
def column (j : ℕ) : QG.Scalar.Microscopic.DefectData x.H where
  source := Q j
  sourceProjection := ⟨(H.project j).2, (H.project j).1⟩
  admitted := good D A hA j * Q j
  supported := by rw [mul_assoc, (H.project j).2]
  contraction := by
    have hQ : IsStarProjection (Q j) := ⟨(H.project j).2, (H.project j).1⟩
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      hQ.norm_le).trans (OccupiedSynthesis.Reserve.good_norm_le D A hA j))
  reserve := OccupiedBank.reserve p H j
  reserveSource := OccupiedBank.reserveSource p H j
  apart := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [mul_apply_eq_comp, adjoint_inner_right, zero_apply, inner_zero_right]
    exact reserve_good_vacancy D A hA _ (reads p H j v) j (Q j w)

local notation "V" => column D A hA H

theorem split (j : ℕ) (v : x.H.E) :
    (V j).second v =
      good D A hA j (Q j v) + OccupiedBank.reserve p H j ((V j).root v) := rfl

/-- The moving projection recovers the good sum without seeing the
defect, while the fixed source kills the entire old column. -/
theorem separate (j : ℕ) (v : x.H.E) :
    D.fixed.fixed ((V j).second v) = 0 ∧
    M₀ ((V j).second v) = good D A hA j (Q j v) := by
  have hs := MovingFixedSeparation.split_old_vector D (good_moving D A hA j (Q j v))
    _ (reads p H j ((V j).root v))
  exact ⟨hs.1, hs.2.2⟩

/-- The entire column, including the norm left by the discarded
coefficient tests, is orthogonal to all other dyads. -/
theorem orthogonal {i j : ℕ} (hij : i ≠ j) (u v : x.H.E) :
    ⟪(V i).second u, (V j).second v⟫_ℂ = 0 := by
  let y := (V i).root u
  let z := (V j).root v
  have hb := MovingVacancyBanks.apart x (oldStrip p) lateStrip (defectReference p)
    (show MovingPatch.defect i ≠ .defect j from fun h => hij (by injection h))
  have hv := VacancyPatchBanks.inner_eq_zero_of_apart x _ _ hb (reads p H i y) (reads p H j z)
  have hc : ⟪OccupiedBank.reserve p H i y, good D A hA j (Q j v)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, reserve_good_vacancy D A hA _ (reads p H i y), map_zero]
  rw [split, split, inner_add_left, inner_add_right, inner_add_right,
    OccupiedSynthesis.Reserve.good_inner_eq_zero D A hA hij,
    reserve_good_vacancy D A hA _ (reads p H j z), hc, hv, add_zero, add_zero]

theorem positiveNumber (j : ℕ) (v : x.H.E) :
    (V j).second v ∈ BindingFixedSource.source x :=
  (BindingFixedSource.source x).add_mem (good_mem_source D A hA j (Q j v))
    (OccupiedBank.mem_source p H j ((V j).root v))

theorem oldCopy_apart (i j d : ℕ) (v : x.H.E) {w : x.H.E}
    (hw : (bank (.oldCopy j d)).reads w) : ⟪(V i).second v, w⟫_ℂ = 0 := by
  have hb := MovingVacancyBanks.apart x (oldStrip p) lateStrip (defectReference p)
    (show MovingPatch.defect i ≠ .oldCopy j d by simp)
  rw [split, inner_add_left, reserve_good_vacancy D A hA _ hw, zero_add]
  exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _ hb (reads p H i _) hw

/-- All four actions commute with both summands of the old column. -/
theorem covariance (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Data (x := x) (Q j)) (j : ℕ) :
    Data (x := x) (V j).second := by
  apply OccupiedCovariance.second (V j) (hQ j) _ (OccupiedBank.covariance p H hQ j)
  have hG := OccupiedActions.covariance D A hA hCov j
  change Data (x := x) (good D A hA j * Q j)
  refine ⟨fun U hU => (hG.momentum U hU).mul_left ((hQ j).momentum U hU), ?_, ?_, ?_⟩
  · intro v
    rw [mul_apply_eq_comp, (hQ j).scalar, hG.scalar, mul_apply_eq_comp]
  · intro v
    rw [mul_apply_eq_comp, (hQ j).mate, hG.mate, mul_apply_eq_comp]
  · intro L hL v
    rw [mul_apply_eq_comp, (hQ j).rotation L hL, hG.rotation L hL, mul_apply_eq_comp]

end QG.Scalar.Binding.OccupiedColumn.Reserve

namespace QG.Scalar.Binding.OccupiedColumn

open MovingVacancyGeometry (defectReference)
open OccupiedSynthesis (E good)
open Canonical.EmissionCovariance (Data)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ)
    (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

private theorem good_vacancy {W : Set ℝ} (V : Vacancy x W) {e : x.H.E}
    (he : V.reads e) (j : ℕ) (v : x.H.E) :
    ⟪good D A hA j v, e⟫_ℂ = 0 :=
  Reserve.reserve_good_vacancy (.original D) A hA V he j v

variable {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

abbrev column := Reserve.column (.original D) A hA H

theorem split (j : ℕ) (v : x.H.E) :
    (column D A hA H j).second v =
      good D A hA j (Q j v) + OccupiedBank.reserve p H j ((column D A hA H j).root v) :=
  Reserve.split (.original D) A hA H j v

end QG.Scalar.Binding.OccupiedColumn
