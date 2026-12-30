import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedColumn
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBlocks
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPreGraphOldBand

/-! The full family of old projections, its common band and actual
occupied completion. -/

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

open OccupiedBlocks (oldProjector)
open private second_mem from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBlocks

local notation "V" => column D A hA H
local notation "P" => oldProjector (V)

private theorem apart : Pairwise fun i j => P i * P j = 0 := by
  intro i j hij
  have h : (V i).second.adjoint * (V j).second = 0 := by
    ext v
    apply ext_inner_left ℂ
    intro w
    rw [mul_apply_eq_comp, adjoint_inner_right, zero_apply, inner_zero_right]
    exact orthogonal D A hA H hij w v
  rw [oldProjector, oldProjector, mul_assoc, ← mul_assoc (V i).second.adjoint,
    h, zero_mul, mul_zero]

private theorem preserves {j : ℕ} {T : x.H.E → x.H.E}
    (h : ∀ v, (V j).second (T v) = T ((V j).second v)) :
    MapsTo T ((P j).range : Set x.H.E) (P j).range := by
  rintro _ ⟨v, rfl⟩
  change T ((V j).second ((V j).second.adjoint v)) ∈ (P j).range
  rw [← h]
  exact second_mem (V) (Q := Q) (fun _ => rfl) _ _

private theorem cut_commutes {j : ℕ} {U : Set Space3} (hU : MeasurableSet U)
    (h : Data (x := x) (V j).second) (v : x.H.E) :
    (V j).second (RowMomentum.cut x U v) = RowMomentum.cut x U ((V j).second v) := by
  let W := (fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' U
  have hW : MeasurableSet W :=
    ((measurable_const (a := c.length / c.hbar)).smul measurable_id) hU
  exact DFunLike.congr_fun (h.momentum W hW).eq v

private theorem recoil (j : ℕ) (h : Data (x := x) (V j).second) (v : x.H.E) :
    RowMomentum.cut x (Metric.ball 0 (recoilRadius j)) ((V j).second v) = (V j).second v := by
  have he : (V j).second (Q j v) = (V j).second v := DFunLike.congr_fun (V j).second_supported v
  have hv : RowMomentum.cut x (Metric.ball 0 (recoilRadius j)) (Q j v) = Q j v :=
    H.recoil j ⟨Q j v, ⟨v, rfl⟩⟩
  conv_lhs => rw [← he]
  rw [← cut_commutes D A hA H Metric.isOpen_ball.measurableSet h, hv, he]

variable (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
  (hQ : ∀ j, Data (x := x) (Q j))

include hCov hQ in
/-- Both discrete multiplicities and every coefficient in the old
range have the same recoil and action laws as their late source. -/
theorem heads : MovingPhysicalLevels.Heads x (P) := by
  have hh := covariance D A hA H hCov hQ
  refine ⟨fun j => ⟨(V j).second_rangeProjection.isSelfAdjoint,
    (V j).second_rangeProjection.isIdempotentElem⟩, apart D A hA H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro j _ ⟨v, rfl⟩
    exact positiveNumber D A hA H j ((V j).second.adjoint v)
  · rintro j ⟨_, v, rfl⟩
    exact recoil D A hA H j (hh j) ((V j).second.adjoint v)
  · exact fun j _ hU => preserves D A hA H (cut_commutes D A hA H hU (hh j))
  · exact fun j => preserves D A hA H (hh j).scalar
  · exact fun j => preserves D A hA H (hh j).mate
  · exact fun j L hL => preserves D A hA H ((hh j).rotation L hL)

theorem oldApart : MovingPhysicalLevels.HeadVacancyOrthogonal p .old (defectReference p) (P) := by
  rintro i j d _ _ ⟨v, rfl⟩ hw
  exact oldCopy_apart D A hA H i j d ((V i).second.adjoint v) hw

private theorem reference (p : Body.Calibration b) :
    ∃ K > (0 : ℝ), ∀ j, |defectReference p j - defectReference p j| ≤ K :=
  ⟨1, one_pos, fun j => by simp⟩

/-- Both pieces of the original column have a common ordinary
band comparable to r^(5/3), before selecting any final law. -/
def oldBand : MovingShiftGraph.HeadBand x (fun j v => P j v) MovingShiftGraph.oldWeight := by
  apply MovingPreGraph.old_head_band (E := E c n) (D.attachment)
    (D.inRows)
    ((by norm_num : 10 ≤ 1024).trans (le_max_left _ _))
    (fun m hm => D.enclosure m ((le_max_right _ _).trans hm)) (reference p)
  intro j v
  let w := (V j).second.adjoint v
  exact ⟨good D A hA j (Q j w), OccupiedBank.reserve p H j ((V j).root w), fun a => A a (Q j w),
    good_hasSum D A hA j (Q j w), reads p H j _, fun _ => OccupiedBank.reference_lower p j, rfl⟩

end QG.Scalar.Binding.OccupiedColumn.Reserve

namespace QG.Scalar.Binding.OccupiedColumn

set_option maxRecDepth 4000

open OccupiedSynthesis (E)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ)
    (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

def oldBand : MovingShiftGraph.HeadBand x
    (fun j v => OccupiedBlocks.oldProjector (column D A hA H) j v) MovingShiftGraph.oldWeight :=
  Reserve.oldBand (.original D) A hA H

end QG.Scalar.Binding.OccupiedColumn
