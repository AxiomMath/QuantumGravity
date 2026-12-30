import QG.Scalar.Integration.Splitting.RegisteredAnchorMixed
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock

/-! Exact total-number projections on the physical mixed raising row. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Fields.OccupiedSandwich Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_mixed_number_mul {H : Hilbert} (N : Spectrum H) (i j : ℕ) :
    N.P (Iic (i : ℝ)) * N.P {(j : ℝ)} = if j ≤ i then N.P {(j : ℝ)} else 0 := by
  rw [← N.inter _ _ measurableSet_Iic (measurableSet_singleton _)]
  by_cases hj : j ≤ i
  · have hSub : ({(j : ℝ)} : Set ℝ) ⊆ Iic (i : ℝ) :=
      singleton_subset_iff.mpr (show (j : ℝ) ∈ Iic (i : ℝ) from mem_Iic.mpr (Nat.cast_le.mpr hj))
    rw [ite_eq_left hj, inter_eq_right.mpr hSub]
  · rw [ite_eq_right hj]
    have he : Iic (i : ℝ) ∩ {(j : ℝ)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      exact hj (Nat.cast_le.mp ((mem_singleton_iff.mp ht.2).symm.trans_le ht.1))
    rw [he]
    exact ContinuousLinearMap.ext fun v => (lawZero N MeasurableSet.empty v).mp measure_empty

private theorem slow_mixed_number_mul_reverse {H : Hilbert} (N : Spectrum H) (i j : ℕ) :
    N.P {(j : ℝ)} * N.P (Iic (i : ℝ)) = if j ≤ i then N.P {(j : ℝ)} else 0 := by
  rw [← N.inter _ _ (measurableSet_singleton _) measurableSet_Iic, inter_comm,
    N.inter _ _ measurableSet_Iic (measurableSet_singleton _)]
  exact slow_mixed_number_mul N i j

/-- Each spin block has input sector `m+1` and output sector `m+2`. -/
theorem slow_mixed_spin_projection {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants)
    (cut : ShearCut) (k m i : ℕ) (a : Spins 3) :
    let P := F.number.P (Iic (i : ℝ))
    let T := cubicMixedSpinBlock F c cut k m a
    P * T = (if m + 2 ≤ i then T else 0) ∧ T * P = (if m + 1 ≤ i then T else 0) := by
  intro P T
  obtain ⟨A, _, hA⟩ := anchor_mixed_cuts F c cut k m a
  obtain ⟨hOut, hIn⟩ := hardFockCollision_count F A
  let Q := F.number.P {((2 + m : ℕ) : ℝ)}
  let E := F.number.P {((1 + m : ℕ) : ℝ)}
  have hL : Q * T = T := by rw [show T = hardFockCollision F A from hA]; exact hOut
  have hR : T * E = T := by rw [show T = hardFockCollision F A from hA]; exact hIn
  have hQL : P * Q = if m + 2 ≤ i then Q else 0 := by
    simpa only [P, Q, Nat.add_comm 2 m] using slow_mixed_number_mul F.number i (2 + m)
  have hER : E * P = if m + 1 ≤ i then E else 0 := by
    simpa only [E, P, Nat.add_comm 1 m] using slow_mixed_number_mul_reverse F.number i (1 + m)
  constructor
  · calc
      P * T = P * (Q * T) := congrArg (P * ·) hL.symm
      _ = _ := by rw [← mul_assoc, hQL]; split <;> simp only [hL, zero_mul]
  · calc
      T * P = (T * E) * P := congrArg (· * P) hR.symm
      _ = _ := by rw [mul_assoc, hER]; split <;> simp only [hR, mul_zero]

private theorem slow_mixed_spin_sum_cut {H : Hilbert} (A B : ℕ → Spins 3 → Op H) {i n : ℕ}
    (hi : i ≤ n)
    (hA : ∀ m ∈ Finset.range (n - 1), ∀ a, A m a = if m + 2 ≤ i then B m a else 0) :
    (∑ m ∈ Finset.range (n - 1), ∑ a : Spins 3, A m a) =
      ∑ m ∈ Finset.range (i - 1), ∑ a : Spins 3, B m a := by
  calc
    _ = ∑ m ∈ Finset.range (i - 1), ∑ a : Spins 3, A m a := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hi 1)) ?_
      intro m hn hm
      apply Finset.sum_eq_zero
      intro a _
      rw [hA m hn a, ite_eq_right (mt (cubicMixedRaise_mem_range i m).mpr hm)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      have hn := Finset.range_mono (Nat.sub_le_sub_right hi 1) hm
      exact Finset.sum_congr rfl fun a _ => (hA m hn a).trans
        (ite_eq_left ((cubicMixedRaise_mem_range i m).mp hm))

/-- Cutting the output at `i` retains exactly the mixed raising row at `i`. -/
theorem slow_mixed_raise_projection_left {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants)
    (cut : ShearCut) (k : ℕ) {i n : ℕ} (hi : i ≤ n) :
    F.number.P (Iic (i : ℝ)) * cubicMixedRaise F c cut k n = cubicMixedRaise F c cut k i := by
  simp only [cubicMixedRaise, Finset.mul_sum]
  exact slow_mixed_spin_sum_cut _ _ hi fun m _ a => (slow_mixed_spin_projection F c cut k m i a).1

/-- An input cutoff at `d` retains at most the forward row with output ceiling `d+1`. -/
theorem slow_mixed_raise_projection_right {H : Hilbert} {h : ℝ} (F : Fock H h) (c : Constants)
    (cut : ShearCut) (k d n : ℕ) :
    cubicMixedRaise F c cut k n * F.number.P (Iic (d : ℝ)) =
      cubicMixedRaise F c cut k (min (d + 1) n) := by
  simp only [cubicMixedRaise, Finset.sum_mul]
  refine slow_mixed_spin_sum_cut _ _ (Nat.min_le_right _ _) ?_
  intro m hm a
  have hn := (cubicMixedRaise_mem_range n m).mp hm
  have he : m + 1 ≤ d ↔ m + 2 ≤ min (d + 1) n := by omega
  simpa only [he] using (slow_mixed_spin_projection F c cut k m d a).2

end QG.Scalar.Integration.RegisteredSplitting
