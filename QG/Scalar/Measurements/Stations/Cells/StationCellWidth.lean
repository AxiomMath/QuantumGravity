import QG.Scalar.Measurements.Stations.Cells.StationCellL2
import QG.Scalar.Measurements.Stations.Cells.StationCellRadial

/-! The common-width L² estimate for the joined physical radial profile. -/

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationCellRow_smooth from QG.Scalar.Measurements.Stations.Cells.StationCellRadial

variable {n : ℕ} {ρ : Type} {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint} {G b y r B : ℝ} {u θ : ℝ × ℝ} {I : Band}
  (T : StationCellChoice M U G b u y r) (F : StationCellBasis n)

/-- The squared common width bounds the ratio of L² mass to derivative energy
for a finite radial mixture supported in separated cells. -/
theorem StationCellChoice.radial_width (hI : StationCellPatch b y r I)
    (hθ : θ ∈ Metric.closedBall u r) (hB : 7 * b / 8 < B)
    {w : ℝ} {ι : Type} [Fintype ι] (cell : ι → Cell)
    (hIn : ∀ i, (cell i).range ⊆ I.range)
    (hMid : ∀ i, (cell i).lower + (cell i).upper = 2 * (cell i).center)
    (hWidth : ∀ i, (cell i).upper - (cell i).lower = w)
    (hSep : ∀ i j, i ≠ j → Disjoint (cell i).range (cell j).range) (a : ι → Bool → ℝ) :
    let f := T.radial F θ cell a
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ I.range ∧
      (∫ t in (0 : ℝ)..B, (f t) ^ 2) ≤ w ^ 2 * ∫ t in (0 : ℝ)..B, (deriv f t) ^ 2 := by
  intro f
  let row (i : ι) := T.row F θ (cell i) (a i)
  have hRow (i : ι) : ContDiff ℝ ∞ (row i) ∧
      tsupport (row i) ⊆ Ioo (cell i).lower (cell i).upper :=
    stationCellRow_smooth T F hI hθ (hIn i) (hMid i) hB (a i)
  have hSupport (i : ι) : tsupport (row i) ⊆ (cell i).range :=
    (hRow i).2.trans Ioo_subset_Icc_self
  have hDisjoint (i j : ι) (hij : i ≠ j) : Disjoint (tsupport (row i)) (tsupport (row j)) :=
    (hSep i j hij).mono (hSupport i) (hSupport j)
  refine ⟨ContDiff.sum (fun i _ => (hRow i).1), ?_, ?_⟩
  · have hUnion : tsupport f ⊆ ⋃ i, tsupport (row i) := by
      refine closure_minimal (fun t ht => ?_)
        (isClosed_iUnion_of_finite fun i => isClosed_tsupport (row i))
      by_contra h
      apply ht
      exact Finset.sum_eq_zero fun i _ =>
        image_eq_zero_of_notMem_tsupport fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
    exact hUnion.trans (iUnion_subset fun i => (hSupport i).trans (hIn i))
  · have hBound (i : ι) :
        (∫ t in (0 : ℝ)..B, (row i t) ^ 2) ≤ w ^ 2 * ∫ t in (0 : ℝ)..B, (deriv (row i) t) ^ 2 := by
      have hOrder := (cell i).ordered.1.trans (cell i).ordered.2
      have hLower := (sub_pos.mpr I.inside.2).trans ((hIn i) (left_mem_Icc.mpr hOrder.le)).1
      have hUpper := ((hIn i) (right_mem_Icc.mpr hOrder.le)).2.trans_le (hI.top.trans hB.le)
      simpa only [hWidth i] using stationCellL2 hLower.le hOrder hUpper.le (hRow i).1 (hRow i).2
    change (∫ t in (0 : ℝ)..B, (∑ i, row i t) ^ 2) ≤
      w ^ 2 * ∫ t in (0 : ℝ)..B, (deriv (fun x => ∑ i, row i x) t) ^ 2
    rw [stationCellJoined_L2 B (fun i => (hRow i).1) hDisjoint,
      stationCellJoined_energy B (fun i => (hRow i).1) hDisjoint, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hBound i

end QG.Scalar.Measurements.Stations
