import QG.Scalar.Integration.LocalTests.RegisteredColourSeries
import QG.Scalar.Integration.LocalTests.RegisteredMiddleRows

/-! Exact reduction of the common colour series on the selected middle guard. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Fields
open RegisteredSubtraction (middle)

set_option autoImplicit false

/-- On the middle guard, the common series is the sum over the selected
interval for every vector in the completed space. -/
theorem middle_common_hasSum (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (j : ℕ)
    (hSelect : ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hj : visible + 7 ≤ j) (n : ℕ) (v : completedHilbert.E) :
    let w := middle c visible stage j v
    HasSum (fun i => if visible ≤ i then commonTerm c visible stage K n i w else 0)
      (visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n w) := by
  let w := middle c visible stage j v
  let I := Finset.Icc (j - 7) (j + 4)
  let D (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  let f (i : ℕ) := if visible ≤ i then commonTerm c visible stage K n i w else 0
  have hOff (i : ℕ) (hi : i ∉ I) : f i = 0 := by
    have hD : D i w = 0 := calc
      _ = D i (∑ k ∈ I, D k w) := congrArg (D i) (hSelect v).symm
      _ = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro k hk
        have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
        exact DFunLike.congr_fun
          (outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hik) w
    have hTerm : commonTerm c visible stage K n i w = 0 := by
      change D i (K n i (D i w)) = 0
      rw [hD, map_zero, map_zero]
    simp only [f, hTerm, ite_self]
  have hSum : (∑ i ∈ I, f i) = visibleSum c visible stage K I n w := by
    simp only [visibleSum, sum_apply, mul_apply_eq_comp]
    refine Finset.sum_congr rfl fun i hi => ite_eq_left ?_
    have hLo := (Finset.mem_Icc.mp hi).1
    omega
  change HasSum f (visibleSum c visible stage K I n w)
  rw [← hSum]
  exact hasSum_sum_of_ne_finset_zero hOff

/-- The bounded row is the guarded raw operator minus the literal common series. -/
theorem middleRow_series (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) (j : ℕ)
    (hSelect : ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hj : visible + 7 ≤ j) (n : ℕ) (v : completedHilbert.E) :
    let M := middle c visible stage j
    middleRow c visible stage K raw j n v =
      M (raw n j (M v) - ∑' i, if visible ≤ i then commonTerm c visible stage K n i (M v) else 0) := by
  intro M
  change M (raw n j (M v) - visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n (M v)) = _
  rw [(middle_common_hasSum c visible stage K j hSelect hj n v).tsum_eq]

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
