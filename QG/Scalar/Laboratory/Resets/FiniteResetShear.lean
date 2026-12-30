import QG.Boson.Shear
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The finite white projection of the physical cut cubic. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Boson

variable {c : Constants} (A : Shear c) (b : WhiteBasis)

private abbrev Triple := ℕ × ℕ × ℕ

private def cubicEntry (i : Triple) : ℝ := A.A (b i.1) (b i.2.1) (b i.2.2)

private def maskedHeadSquare (m : ℕ) (i : Triple) : ℝ :=
  if i.1 < m then (cubicEntry A b i)^2 else 0

private theorem headSquare_nonnegative (m : ℕ) (i : Triple) :
    0 ≤ maskedHeadSquare A b m i := by
  unfold maskedHeadSquare
  split <;> positivity

private theorem headSlice_summable (m i : ℕ) :
    Summable (fun j : ℕ × ℕ => maskedHeadSquare A b m (i,j)) := by
  by_cases hi : i < m
  · simpa [maskedHeadSquare, cubicEntry, hi] using (A.hs b (b i)).1
  · simp [maskedHeadSquare, hi]

private theorem headSquare_summable (m : ℕ) :
    Summable (maskedHeadSquare A b m) := by
  refine (summable_prod_of_nonneg (headSquare_nonnegative A b m)).mpr
    ⟨headSlice_summable A b m, ?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range m)
  intro i hi
  simp [maskedHeadSquare, Finset.mem_range.not.mp hi]

private theorem headSquare_bound (m : ℕ) :
    (∑' i, maskedHeadSquare A b m i) ≤ (m : ℝ) * (contractionCost A.C / 2^A.cut.first) := by
  rw [(headSquare_summable A b m).tsum_prod' (headSlice_summable A b m)]
  rw [tsum_eq_sum (s := Finset.range m) (fun i hi => by
    simp [maskedHeadSquare, Finset.mem_range.not.mp hi])]
  calc
    _ ≤ ∑ _i ∈ Finset.range m, contractionCost A.C / 2^A.cut.first := by
      apply Finset.sum_le_sum
      intro i hi
      have hmi := Finset.mem_range.mp hi
      simpa [maskedHeadSquare, cubicEntry, hmi, b.orthonormal.norm_eq_one i] using (A.hs b (b i)).2
    _ = _ := by simp

/-- Keep exactly the cubic coefficients with a leg in the first (m)
white modes of the chosen orthonormal basis. -/
def finiteResetCubicEntry (m : ℕ) (i : Triple) : ℝ :=
  if i.1 < m ∨ i.2.1 < m ∨ i.2.2 < m then cubicEntry A b i else 0

private def cycle : Triple ≃ Triple where
  toFun i := (i.2.1, i.2.2, i.1)
  invFun i := (i.2.2, i.1, i.2.1)
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

private theorem cubicEntry_cycle (i : Triple) :
    cubicEntry A b (cycle i) = cubicEntry A b i := by
  unfold cubicEntry
  change A.A (b i.2.1) (b i.2.2) (b i.1) = _
  rw [A.swap₂, A.swap₁]

private theorem finiteResetCubicEntry_bound (m : ℕ) (i : Triple) :
    finiteResetCubicEntry A b m i ^ 2 ≤
      maskedHeadSquare A b m i + maskedHeadSquare A b m (cycle i) +
        maskedHeadSquare A b m (cycle (cycle i)) := by
  have h0 := headSquare_nonnegative A b m i
  have h1 := headSquare_nonnegative A b m (cycle i)
  have h2 := headSquare_nonnegative A b m (cycle (cycle i))
  by_cases h : i.1 < m ∨ i.2.1 < m ∨ i.2.2 < m
  · rw [finiteResetCubicEntry, ite_eq_left h]
    rcases h with h | h | h
    · rw [maskedHeadSquare, ite_eq_left h]
      linarith
    · have he : maskedHeadSquare A b m (cycle i) = cubicEntry A b i ^ 2 := by
        rw [maskedHeadSquare, ite_eq_left (show (cycle i).1 < m from h), cubicEntry_cycle]
      linarith
    · have he : maskedHeadSquare A b m (cycle (cycle i)) = cubicEntry A b i ^ 2 := by
        rw [maskedHeadSquare, ite_eq_left (show (cycle (cycle i)).1 < m from h),
          cubicEntry_cycle, cubicEntry_cycle]
      linarith
  · rw [finiteResetCubicEntry, ite_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- The surviving cubic tensor is square summable. Its squared norm
costs at most three single-leg contraction sums for the finite span. -/
theorem finiteResetCubic_square (m : ℕ) :
    Summable (fun i => finiteResetCubicEntry A b m i ^ 2) ∧
      (∑' i, finiteResetCubicEntry A b m i ^ 2) ≤
        3 * (m : ℝ) * (contractionCost A.C / 2^A.cut.first) := by
  let f := maskedHeadSquare A b m
  have hf : Summable f := headSquare_summable A b m
  have h1 : Summable (f ∘ cycle) := cycle.summable_iff.mpr hf
  have h2 : Summable (f ∘ (cycle.trans cycle)) := (cycle.trans cycle).summable_iff.mpr hf
  have hs : Summable (fun i => f i + f (cycle i) + f (cycle (cycle i))) :=
    (hf.add h1).add h2
  have hF := Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (finiteResetCubicEntry_bound A b m) hs
  refine ⟨hF, (hF.tsum_le_tsum (finiteResetCubicEntry_bound A b m) hs).trans ?_⟩
  change (∑' i, (f i + (f ∘ cycle) i + (f ∘ (cycle.trans cycle)) i)) ≤ _
  rw [(hf.add h1).tsum_add h2, hf.tsum_add h1]
  change (∑' i, f i) + (∑' i, f (cycle i)) + (∑' i, f ((cycle.trans cycle) i)) ≤ _
  rw [cycle.tsum_eq f, (cycle.trans cycle).tsum_eq f]
  have hh : (∑' i, f i) ≤ (m : ℝ) * (contractionCost A.C / 2^A.cut.first) :=
    headSquare_bound A b m
  linarith

end QG.Scalar.Laboratory
