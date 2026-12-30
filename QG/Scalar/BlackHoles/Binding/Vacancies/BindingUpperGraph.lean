import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperCover

/-! The graph defect on the upper cells of the physical radial comparison. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical.RadialDelay

namespace QG.Scalar.Binding.BindingUpper

open private cut_fixes_of_subset from QG.Scalar.BlackHoles.Binding.Vacancies.BindingBandGraph

variable {H : Hilbert} (M : UpperMesh) (A : Spectrum H)

private theorem sum_cells (s : Finset ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (hc : ∀ e ∈ I, ∃ j ∈ s, e ∈ M.cell j) {v : H.E} (hv : A.P I v = v) :
    ∑ j ∈ s, A.P (M.cell j) v = v := by
  have hUnion : I ⊆ ⋃ j, M.cell j := by
    intro e he
    obtain ⟨j, _, hj⟩ := hc e he
    exact mem_iUnion.mpr ⟨j, hj⟩
  have h := A.add M.cell (fun _ => measurableSet_Ico) (disjoint M) v
  rw [cut_fixes_of_subset A (T := ⋃ j, M.cell j) hI (MeasurableSet.iUnion fun _ => measurableSet_Ico) hUnion hv] at h
  refine (hasSum_sum_of_ne_finset_zero (s := s) ?_).unique h
  intro j hj
  have hEmpty : M.cell j ∩ I = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨k, hk, he'⟩ := hc e he.2
    exact Set.disjoint_left.mp (disjoint M (show j ≠ k by rintro rfl; exact hj hk)) he.1 he'
  calc
    _ = (A.P (M.cell j) * A.P I) v := by rw [mul_apply_eq_comp, hv]
    _ = A.P ∅ v := by rw [← A.inter (M.cell j) I measurableSet_Ico hI, hEmpty]
    _ = 0 := (lawZero A MeasurableSet.empty v).mp measure_empty

private def center (j : ℕ) : ℝ := (M.edge j + M.edge (j + 1)) / 2

private def remainder (s : Finset ℕ) (e : ℝ) : ℂ :=
  ∑ j ∈ s, ind (M.cell j) e * ((e + -center M j : ℝ) : ℂ)

private theorem remainder_cell {s : Finset ℕ} {j : ℕ} (hj : j ∈ s) {e : ℝ} (he : e ∈ M.cell j) :
    remainder M s e = ((e + -center M j : ℝ) : ℂ) := by
  rw [remainder, Finset.sum_eq_single_of_mem j hj]
  · simp [ind, he]
  · intro k _ hkj
    have hOff : e ∉ M.cell k := fun h => Set.disjoint_left.mp (disjoint M hkj) h he
    simp [ind, hOff]

private theorem remainder_bound (s : Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ j ∈ s, M.edge (j+1) - M.edge j ≤ ε) :
    IsBoundedBorel (remainder M s) ∧ ‖A.bounded (remainder M s)‖ ≤ ε / 2 := by
  have hb (e : ℝ) : ‖remainder M s e‖ ≤ ε / 2 := by
    by_cases h : ∃ j ∈ s, e ∈ M.cell j
    · obtain ⟨j, hj, he⟩ := h
      rw [remainder_cell M hj he, Complex.norm_real, Real.norm_eq_abs]
      have hl := he.1
      have hr := he.2
      specialize hw j hj
      unfold center
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · push Not at h
      have hz : remainder M s e = 0 := Finset.sum_eq_zero fun j hj => by simp [ind, h j hj]
      rw [hz, norm_zero]
      positivity
  have hm : Measurable (remainder M s) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact (indBB (show MeasurableSet (M.cell j) from measurableSet_Ico)).1.mul
      (Complex.measurable_ofReal.comp (measurable_id.add measurable_const))
  have hf : IsBoundedBorel (remainder M s) := ⟨hm, _, hb⟩
  exact ⟨hf, boundedNorm A hf (by positivity) hb⟩

private theorem cell_graph {s : Finset ℕ} (hf : IsBoundedBorel (remainder M s))
    {j : ℕ} (hj : j ∈ s) {v : H.E} (hv : A.P (M.cell j) v = v) :
    Graph A.operator v (A.bounded (remainder M s) v + center M j • v) := by
  let f (e : ℝ) : ℂ := ((e + -center M j : ℝ) : ℂ)
  have hm : Measurable f := Complex.measurable_ofReal.comp (measurable_id.add measurable_const)
  have hC : MeasurableSet (M.cell j) := measurableSet_Ico
  have hEq : f * ind (M.cell j) = remainder M s * ind (M.cell j) := by
    ext e
    by_cases he : e ∈ M.cell j
    · rw [Pi.mul_apply, Pi.mul_apply, remainder_cell M hj he]
    · simp [ind, he]
  have hb : IsBoundedBorel (f * ind (M.cell j)) := hEq.symm ▸ bbMul hf (indBB hC)
  have h := multOnBounded A hm (indBB hC) hb v
  rw [hEq, ← boundedMul A hf (indBB hC), boundedInd A hC, hv] at h
  apply (shiftGraph A (-center M j) _ _).mp
  simpa only [neg_smul, add_neg_cancel_right] using h

private theorem cells_graph {s : Finset ℕ} (hf : IsBoundedBorel (remainder M s))
    (u : ℕ → H.E) (hu : ∀ j ∈ s, A.P (M.cell j) (u j) = u j) :
    Graph A.operator (∑ j ∈ s, u j)
      (A.bounded (remainder M s) (∑ j ∈ s, u j) + ∑ j ∈ s, center M j • u j) := by
  let w (j : ℕ) := A.bounded (remainder M s) (u j) + center M j • u j
  have h : (∑ j ∈ s, (u j, w j)) ∈ A.operator.graph :=
    A.operator.graph.sum_mem fun j hj => graphMem.mp (cell_graph M A hf hj (hu j hj))
  have hSum : (∑ j ∈ s, (u j, w j)) = (∑ j ∈ s, u j, ∑ j ∈ s, w j) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  rw [hSum] at h
  simpa only [w, Finset.sum_add_distrib, map_sum] using graphMem.mpr h

/-- A single vector needs only cell support of its own projected images.
The common midpoint multiplier gives both graph outputs with error
independent of the number of occupied cells. -/
theorem comparison (T : Unitary H H) :
    ∀ᶠ m : ℝ in atTop, ∀ v z : H.E,
      A.P (BindingMesh.bandHull (m / 2) (2 * m)) v = v →
      (∀ j, A.P (M.cell j) (T (A.P (M.cell j) v)) = T (A.P (M.cell j) v)) →
      Graph A.operator v z →
      ∃ y, Graph A.operator (T v) y ∧ ‖y - T z‖ ≤ Real.exp (-((m/4)^16)) * ‖v‖ := by
  filter_upwards [cover M] with m hm
  intro v z hv hT hz
  obtain ⟨s, hc, hw⟩ := hm
  obtain ⟨hf, hb⟩ := remainder_bound M A s (Real.exp_pos _).le hw
  let u (j : ℕ) := A.P (M.cell j) v
  have hu (j : ℕ) (_ : j ∈ s) : A.P (M.cell j) (u j) = u j := by
    change (A.P (M.cell j) * A.P (M.cell j)) v = _
    rw [← A.inter (M.cell j) (M.cell j) measurableSet_Ico measurableSet_Ico, inter_self]
  have hsum : ∑ j ∈ s, u j = v := sum_cells M A s measurableSet_Ico hc hv
  have h₁ := cells_graph M A hf u hu
  have h₂ := cells_graph M A hf (fun j => T (u j)) (fun j _ => hT j)
  rw [hsum] at h₁
  have htime (j) : center M j • T (u j) = T (center M j • u j) := by
    rw [← Complex.coe_smul (center M j) (u j), map_smul, Complex.coe_smul]
  simp_rw [htime, ← map_sum, hsum] at h₂
  refine ⟨_, h₂, ?_⟩
  rw [graphUnique hz h₁, map_add, add_sub_add_right_eq_sub]
  let R := A.bounded (remainder M s)
  calc
    ‖R (T v) - T (R v)‖ ≤ ‖R (T v)‖ + ‖T (R v)‖ := norm_sub_le _ _
    _ ≤ ‖R‖ * ‖v‖ + ‖R‖ * ‖v‖ := by
      rw [T.norm_map]
      exact add_le_add (by simpa only [T.norm_map] using R.le_opNorm (T v)) (R.le_opNorm v)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (norm_nonneg _)

end QG.Scalar.Binding.BindingUpper
