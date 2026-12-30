import QG.Scalar.Fields.Reconstruction.IdlePhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Tagged quadrature on the chronological edges of the actual causal partition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace

namespace QG.Scalar.Fields

open QG.ScalarModel

variable {I : Set ℝ}

private theorem partition_edge_lt_step (P : ScalarModel.Partition I) {k : ℕ} (hk : k < P.n) :
    P.edge k < P.edge (k + 1) :=
  (P.ordered ⟨k, hk⟩).1.trans (P.ordered ⟨k, hk⟩).2

private theorem partition_edge_mono (P : ScalarModel.Partition I) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ P.n) : P.edge j ≤ P.edge k := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    exact (ih (Nat.le_of_succ_le hk)).trans (partition_edge_lt_step P (Nat.lt_of_succ_le hk)).le

private theorem partition_cell_subset (P : ScalarModel.Partition I) {a b : ℝ}
    (ha : P.edge 0 = a) (hb : P.edge P.n = b) (j : Fin P.n) :
    Icc (P.edge j) (P.edge (j.val + 1)) ⊆ Icc a b := by
  rw [← ha, ← hb]
  exact Icc_subset_Icc (partition_edge_mono P (Nat.zero_le _) j.isLt.le)
    (partition_edge_mono P (Nat.succ_le_of_lt j.isLt) le_rfl)

private theorem partition_tag_mem (P : ScalarModel.Partition I) {a b : ℝ}
    (ha : P.edge 0 = a) (hb : P.edge P.n = b) (j : Fin P.n) : P.node j ∈ Icc a b :=
  partition_cell_subset P ha hb j (Ioo_subset_Icc_self (P.ordered j))

private theorem partition_width_le_mesh (P : ScalarModel.Partition I) (j : Fin P.n) :
    P.width j ≤ P.mesh := by
  exact le_ciSup (Set.finite_range P.width).bddAbove j

private theorem partition_sum_width (P : ScalarModel.Partition I) {a b : ℝ}
    (ha : P.edge 0 = a) (hb : P.edge P.n = b) :
    ∑ j, P.width j = b - a := by
  simp_rw [ScalarModel.Partition.width]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => P.edge (k + 1) - P.edge k),
    Finset.sum_range_sub P.edge, ha, hb]

private theorem waitPartition_edges (d : History) (i : ℕ) (P : ScalarModel.Partition (ScalarModel.interior d i)) :
    P.edge 0 = min 0 (waitTime d i) ∧ P.edge P.n = max 0 (waitTime d i) := by
  rcases lt_trichotomy 0 (waitTime d i) with h | h | h
  · simpa only [ScalarModel.interior, uIoo_of_lt h, csInf_Ioo h, csSup_Ioo h,
      min_eq_left h.le, max_eq_right h.le] using P.ends
  · have hz : waitTime d i = 0 := h.symm
    simpa [ScalarModel.interior, hz] using P.ends
  · simpa only [ScalarModel.interior, uIoo_of_gt h, csInf_Ioo h, csSup_Ioo h,
      min_eq_right h.le, max_eq_left h.le] using P.ends

/-- Every tag belongs to the actual open signed wait. -/
theorem waitPartition_node_mem (d : History) (i : ℕ)
    (P : ScalarModel.Partition (ScalarModel.interior d i)) (j : Fin P.n) :
    P.node j ∈ ScalarModel.interior d i := by
  obtain ⟨ha, hb⟩ := waitPartition_edges d i P
  change P.node j ∈ Ioo (min 0 (waitTime d i)) (max 0 (waitTime d i))
  rw [← ha, ← hb]
  exact ⟨(partition_edge_mono P (Nat.zero_le _) j.isLt.le).trans_lt (P.ordered j).1,
    (P.ordered j).2.trans_le (partition_edge_mono P (Nat.succ_le_of_lt j.isLt) le_rfl)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The sum uses the positive subinterval lengths of the partition, even when the
parameterized history traverses the wait in the opposite direction. -/
def taggedWaitSum (P : ScalarModel.Partition I) (f : ℝ → E) : E :=
  ∑ j, P.width j • f (P.node j)

/-- A bound from a modulus of continuity, uniform over every partition with the stated
chronological endpoints and every choice of tags. -/
theorem taggedWaitSum_error_le (P : ScalarModel.Partition I) {a b δ C : ℝ}
    (ha : P.edge 0 = a) (hb : P.edge P.n = b)
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (hmesh : P.mesh < δ)
    (hmod : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, dist t u < δ → ‖f t - f u‖ ≤ C) :
    ‖taggedWaitSum P f - ∫ t in a..b, f t‖ ≤ C * (b - a) := by
  have hI (j : Fin P.n) : IntervalIntegrable f volume (P.edge j) (P.edge (j.val + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (partition_edge_lt_step P j.isLt).le]
    exact hf.mono (partition_cell_subset P ha hb j)
  have hsplit : (∑ j : Fin P.n, ∫ t in P.edge j..P.edge (j.val + 1), f t) =
      ∫ t in a..b, f t := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ t in P.edge k..P.edge (k + 1), f t),
      ← ha, ← hb]
    exact intervalIntegral.sum_integral_adjacent_intervals fun k hk => hI ⟨k, hk⟩
  rw [taggedWaitSum, ← hsplit, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin P.n, ‖P.width j • f (P.node j) -
        ∫ t in P.edge j..P.edge (j.val + 1), f t‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin P.n, C * P.width j := by
      apply Finset.sum_le_sum
      intro j _
      have he := (partition_edge_lt_step P j.isLt).le
      rw [ScalarModel.Partition.width, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const (hI j)]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := P.edge j) (b := P.edge (j.val + 1))
        (f := fun t => f (P.node j) - f t) (C := C) ?_
      · simpa only [ScalarModel.Partition.width, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
          using h
      · intro t ht
        have ht' : t ∈ Icc (P.edge j) (P.edge (j.val + 1)) :=
          uIcc_of_le he ▸ uIoc_subset_uIcc ht
        apply hmod _ (partition_tag_mem P ha hb j) _ (partition_cell_subset P ha hb j ht')
        apply lt_of_le_of_lt _ ((partition_width_le_mesh P j).trans_lt hmesh)
        rw [Real.dist_eq, abs_le]
        exact ⟨by dsimp [ScalarModel.Partition.width]; linarith [(P.ordered j).1, ht'.2],
          by dsimp [ScalarModel.Partition.width]; linarith [(P.ordered j).2, ht'.1]⟩
    _ = _ := by rw [← Finset.mul_sum, partition_sum_width P ha hb]

/-- Tagged sums converge uniformly over all partitions of sufficiently
small mesh. The integral uses the absolute chronological order. -/
theorem taggedWaitSum_uniform (d : History) (i : ℕ) {f : ℝ → E}
    (hf : ContinuousOn f (uIcc 0 (waitTime d i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : ScalarModel.Partition (ScalarModel.interior d i), P.mesh < δ →
      ‖taggedWaitSum P f -
        ∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), f t‖ < ε := by
  let a := min 0 (waitTime d i)
  let b := max 0 (waitTime d i)
  have hab : 0 ≤ b - a := sub_nonneg.mpr (min_le_max)
  let C := ε / (b - a + 1)
  have hC : 0 < C := div_pos hε (by linarith)
  have hCu : C * (b - a) < ε := by
    have hden : C * (b - a + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hden, hC]
  obtain ⟨δ, hδ, hmod⟩ :=
    (Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)) C hC
  refine ⟨δ, hδ, fun P hP => ?_⟩
  obtain ⟨ha, hb⟩ := waitPartition_edges d i P
  refine (taggedWaitSum_error_le P ha hb hf hP ?_).trans_lt hCu
  intro t ht u hu htu
  exact le_of_lt (by simpa only [dist_eq_norm] using hmod t ht u hu htu)

omit [CompleteSpace E] in
/-- The chronological integral and the signed wait integral have opposite
signs precisely on a backward wait. -/
theorem chronologicalWaitIntegral (t : ℝ) (f : ℝ → E) :
    (∫ s in min 0 t..max 0 t, f s) =
      if 0 ≤ t then (∫ s in 0..t, f s) else -(∫ s in 0..t, f s) := by
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · have ht := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right ht, max_eq_left ht, intervalIntegral.integral_symm]

end QG.Scalar.Fields
