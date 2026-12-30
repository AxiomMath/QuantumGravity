import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph

/-! The lower-endpoint energy symbol on the actual upper-clock cells. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.RadialDelay Canonical.UpperClock
open private upperWidth_rapid upperEdge_nonneg
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth

set_option autoImplicit false

/-- Replace physical energy in each upper mesh cell by its lower endpoint. -/
def newtonCellEnergy (c : Constants) (M : UpperMesh) (e : ℝ) : ℂ :=
  ∑' j, ((c.mass * M.edge j : ℝ) : ℂ) * ind (cellEvent c M j) e

theorem measurable_newtonCellEnergy (c : Constants) (M : UpperMesh) :
    Measurable (newtonCellEnergy c M) := by
  unfold newtonCellEnergy
  refine Measurable.tsum fun j => ?_
  unfold ind
  exact measurable_const.mul ((measurable_const : Measurable (1 : ℝ → ℂ)).indicator
    (cellEvent_measurable c M j))

private theorem newtonCellEnergy_other_cell (c : Constants) (M : UpperMesh)
    {e : ℝ} {i j : ℕ} (he : e ∈ cellEvent c M j) (hij : i ≠ j) :
    ((c.mass * M.edge i : ℝ) : ℂ) * ind (cellEvent c M i) e = 0 := by
  have hDisjoint : Disjoint (cellEvent c M i) (cellEvent c M j) :=
    cellEvent_pairwiseDisjoint c M hij
  have hi : e ∉ cellEvent c M i := fun hi => Set.disjoint_left.mp hDisjoint hi he
  simp [ind, hi]

private theorem newtonCellEnergy_hasSum_on_cell (c : Constants) (M : UpperMesh)
    {e : ℝ} {j : ℕ} (he : e ∈ cellEvent c M j) :
    HasSum (fun i => ((c.mass * M.edge i : ℝ) : ℂ) * ind (cellEvent c M i) e)
      ((c.mass * M.edge j : ℝ) : ℂ) := by
  simpa only [ind, indicator_of_mem he, Pi.one_apply, mul_one] using
    (hasSum_single j (fun i hi => newtonCellEnergy_other_cell c M he hi))

private theorem newtonCellEnergy_hasSum_off_cells (c : Constants) (M : UpperMesh)
    {e : ℝ} (he : ∀ j, e ∉ cellEvent c M j) :
    HasSum (fun j => ((c.mass * M.edge j : ℝ) : ℂ) * ind (cellEvent c M j) e) 0 := by
  have hZero : (fun j => ((c.mass * M.edge j : ℝ) : ℂ) * ind (cellEvent c M j) e) =
      fun _ : ℕ => (0 : ℂ) := by
    funext j
    simp [ind, he j]
  rw [hZero]
  exact hasSum_zero

theorem newtonCellEnergy_hasSum (c : Constants) (M : UpperMesh) (e : ℝ) :
    HasSum (fun j => ((c.mass * M.edge j : ℝ) : ℂ) * ind (cellEvent c M j) e)
      (newtonCellEnergy c M e) := by
  by_cases h : ∃ j, e ∈ cellEvent c M j
  · obtain ⟨j, hj⟩ := h
    exact (newtonCellEnergy_hasSum_on_cell c M hj).summable.hasSum
  · exact (newtonCellEnergy_hasSum_off_cells c M (not_exists.mp h)).summable.hasSum

/-- The lower-endpoint error is bounded after multiplication by any fixed
power of one plus the nonnegative physical energy. -/
theorem newtonCellEnergy_width (c : Constants) (M : UpperMesh) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ e ≥ (0 : ℝ), (1 + e) ^ k * ‖(e : ℂ) - newtonCellEnergy c M e‖ ≤ C := by
  obtain ⟨D, hD, hWidth⟩ := upperWidth_rapid M k
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let K := max 1 c.mass
  let split := c.mass * M.B
  let high := K ^ k * c.mass * D
  let low := (1 + split) ^ k * split
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hSplit : 0 ≤ split := mul_nonneg hm.le M.low.le
  have hHigh : 0 ≤ high := mul_nonneg (mul_nonneg (pow_nonneg hK _) hm.le) hD
  refine ⟨max high low, hHigh.trans (le_max_left _ _), fun e he => ?_⟩
  by_cases h : split ≤ e
  · have hUnion : e ∈ ⋃ j, cellEvent c M j := by
      rw [iUnion_cellEvent]
      exact h
    obtain ⟨j, hj⟩ := mem_iUnion.mp hUnion
    have hCell := hj
    rw [cellEvent_eq_Ico] at hCell
    have hScale : 1 + e ≤ K * (1 + M.edge (j + 1)) := calc
      _ ≤ 1 + c.mass * M.edge (j + 1) := add_le_add_right hCell.2.le 1
      _ ≤ K + K * M.edge (j + 1) := add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (upperEdge_nonneg M _))
      _ = _ := by ring
    rw [newtonCellEnergy, (newtonCellEnergy_hasSum_on_cell c M hj).tsum_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hCell.1)]
    calc
      _ ≤ (K * (1 + M.edge (j + 1))) ^ k * (c.mass * (M.edge (j + 1) - M.edge j)) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hScale k)
          _ (sub_nonneg.mpr hCell.1) (pow_nonneg (hScale.trans' (by positivity)) _)
        rw [mul_sub]
        exact sub_le_sub_right hCell.2.le _
      _ = (K ^ k * c.mass) * ((1 + M.edge (j + 1)) ^ k * (M.edge (j + 1) - M.edge j)) := by
        rw [mul_pow]
        ring
      _ ≤ high := mul_le_mul_of_nonneg_left (hWidth j) (mul_nonneg (pow_nonneg hK _) hm.le)
      _ ≤ _ := le_max_left _ _
  · have hOff (j : ℕ) : e ∉ cellEvent c M j := by
      intro hj
      have hUnion : e ∈ ⋃ i, cellEvent c M i := mem_iUnion.mpr ⟨j, hj⟩
      rw [iUnion_cellEvent] at hUnion
      exact h hUnion
    have heSplit : e ≤ split := (lt_of_not_ge h).le
    rw [newtonCellEnergy, (newtonCellEnergy_hasSum_off_cells c M hOff).tsum_eq,
      sub_zero, Complex.norm_real, Real.norm_of_nonneg he]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right heSplit 1) k)
      heSplit he (by positivity)).trans (le_max_right high low)

end QG.Scalar.Fields
