import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice
import QG.Scalar.Integration.Placement.RegisteredCutAlgebra

/-! Count support for the finite sum of raised blocks and their adjoints. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev slowRaiseCap (k : ℕ) : ℝ :=
  r k ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r k)))

private abbrev slowRaiseIndices (k d : ℕ) : Finset ℕ :=
  Finset.range (⌊slowRaiseCap k⌋₊ + 1 - d)

/-- Both the original count and the raised count lie below the slow cap. -/
def slowRaise (k d : ℕ) (T : ℕ → Op completedHilbert) : Op completedHilbert :=
  ∑ m ∈ slowRaiseIndices k d, T m

private theorem slow_count_projection_mul (N : Spectrum completedHilbert) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : B ⊆ A) : N.P A * N.P B = N.P B := by
  rw [← N.inter _ _ hA hB, inter_eq_right.mpr h]

private theorem slow_count_reverse_mul (N : Spectrum completedHilbert) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A ⊆ B) : N.P A * N.P B = N.P A := by
  rw [← N.inter _ _ hA hB, inter_eq_left.mpr h]

private theorem slow_count_block_support (N : Spectrum completedHilbert) {i j : ℕ}
    {T : Op completedHilbert} (h : N.P {(j : ℝ)} * T * N.P {(i : ℝ)} = T) :
    (N.P {(j : ℝ)} * T = T ∧ T * N.P {(i : ℝ)} = T) ∧
      (N.P {(i : ℝ)} * T.adjoint = T.adjoint ∧ T.adjoint * N.P {(j : ℝ)} = T.adjoint) := by
  let P := N.P {(i : ℝ)}
  let Q := N.P {(j : ℝ)}
  have hP : P * P = P := slow_count_projection_mul N (measurableSet_singleton _)
    (measurableSet_singleton _) subset_rfl
  have hQ : Q * Q = Q := slow_count_projection_mul N (measurableSet_singleton _)
    (measurableSet_singleton _) subset_rfl
  change Q * T * P = T at h
  have hLeft : Q * T = T := calc
    _ = Q * (Q * T * P) := congrArg (Q * ·) h.symm
    _ = T := by rw [← mul_assoc, ← mul_assoc, hQ, h]
  have hRight : T * P = T := calc
    _ = Q * T * P * P := congrArg (· * P) h.symm
    _ = T := by rw [mul_assoc (Q * T), hP, h]
  have hPA : P.adjoint = P := (N.symm _ (measurableSet_singleton (i : ℝ))).adjoint_eq
  have hQA : Q.adjoint = Q := (N.symm _ (measurableSet_singleton (j : ℝ))).adjoint_eq
  refine ⟨⟨hLeft, hRight⟩, ?_, ?_⟩
  · have h := congrArg adjoint hRight
    change (T.comp P).adjoint = T.adjoint at h
    rw [adjoint_comp, hPA] at h
    exact h
  · have h := congrArg adjoint hLeft
    change (Q.comp T).adjoint = T.adjoint at h
    rw [adjoint_comp, hQA] at h
    exact h

private theorem slow_count_block_zero (N : Spectrum completedHilbert) {i n : ℕ}
    {T : Op completedHilbert} (hT : T * N.P {(i : ℝ)} = T) (hne : i ≠ n)
    {v : completedHilbert.E} (hv : N.P {(n : ℝ)} v = v) : T v = 0 := by
  have hdis : ({(i : ℝ)} : Set ℝ) ∩ {(n : ℝ)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have he : (i : ℝ) = (n : ℝ) := (mem_singleton_iff.mp hx.1).symm.trans (mem_singleton_iff.mp hx.2)
    exact hne (by exact_mod_cast he)
  have hz : N.P {(i : ℝ)} v = 0 := calc
    _ = (N.P {(i : ℝ)} * N.P {(n : ℝ)}) v := congrArg (N.P {(i : ℝ)}) hv.symm
    _ = 0 := by
      rw [← N.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hdis]
      exact (lawZero N MeasurableSet.empty v).mp measure_empty
  rw [← hT, mul_apply_eq_comp, hz, map_zero]

private theorem slow_raise_mem_cap {k d m : ℕ} (hm : m ∈ slowRaiseIndices k d) :
    ((m + d : ℕ) : ℝ) ≤ slowRaiseCap k := by
  have hi := Finset.mem_range.mp hm
  have hnat : m + d ≤ ⌊slowRaiseCap k⌋₊ := by omega
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))

private theorem slow_raise_adjoint_sum (k d : ℕ) (T : ℕ → Op completedHilbert) :
    (slowRaise k d T).adjoint = ∑ m ∈ slowRaiseIndices k d, (T m).adjoint :=
  map_sum adjoint T (slowRaiseIndices k d)

/-- The cap holds for each block and each reverse block, independently of
orthogonality of their outputs. -/
theorem slow_raise_cap (k d : ℕ) (N : Spectrum completedHilbert) (T : ℕ → Op completedHilbert)
    (hT : ∀ m : ℕ, N.P {((m+d : ℕ) : ℝ)} * T m * N.P {(m : ℝ)} = T m) :
    (slowRaise k d T + (slowRaise k d T).adjoint) * N.P (Iic (slowRaiseCap k)) =
      slowRaise k d T + (slowRaise k d T).adjoint := by
  rw [add_mul, slow_raise_adjoint_sum, slowRaise, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    have h := (slow_count_block_support N (hT m)).1.2
    have hm' : (m : ℝ) ≤ slowRaiseCap k :=
      (Nat.cast_le.mpr (Nat.le_add_right m d)).trans (slow_raise_mem_cap hm)
    calc
      _ = (T m * N.P {(m : ℝ)}) * N.P (Iic (slowRaiseCap k)) := by rw [h]
      _ = T m := by
        rw [mul_assoc, slow_count_reverse_mul N (measurableSet_singleton _) measurableSet_Iic
          (singleton_subset_iff.mpr hm'), h]
  · apply Finset.sum_congr rfl
    intro m hm
    have h := (slow_count_block_support N (hT m)).2.2
    calc
      _ = ((T m).adjoint * N.P {((m + d : ℕ) : ℝ)}) * N.P (Iic (slowRaiseCap k)) := by rw [h]
      _ = (T m).adjoint := by
        rw [mul_assoc, slow_count_reverse_mul N (measurableSet_singleton _) measurableSet_Iic
          (singleton_subset_iff.mpr (slow_raise_mem_cap hm)), h]

/-- The input count selects at most one block in each direction. -/
theorem slow_raise_slice (k d : ℕ) (N : Spectrum completedHilbert) (T : ℕ → Op completedHilbert)
    (hT : ∀ m : ℕ, N.P {((m+d : ℕ) : ℝ)} * T m * N.P {(m : ℝ)} = T m)
    (n : ℕ) (v : completedHilbert.E) (hv : N.P {(n : ℝ)} v = v) :
    slowRaise k d T v = (if n ∈ slowRaiseIndices k d then T n v else 0) ∧
    (slowRaise k d T).adjoint v =
      (if d ≤ n ∧ n - d ∈ slowRaiseIndices k d then (T (n - d)).adjoint v else 0) := by
  constructor
  · rw [slowRaise, _root_.sum_apply]
    calc
      _ = ∑ m ∈ slowRaiseIndices k d, if m = n then T m v else 0 := by
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m = n
        · rw [ite_eq_left hm]
        · rw [ite_eq_right hm, slow_count_block_zero N (slow_count_block_support N (hT m)).1.2 hm hv]
      _ = _ := Finset.sum_ite_eq' _ _ _
  · rw [slow_raise_adjoint_sum, _root_.sum_apply]
    by_cases hd : d ≤ n
    · simp only [hd, true_and]
      calc
        _ = ∑ m ∈ slowRaiseIndices k d, if m = n - d then (T m).adjoint v else 0 := by
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : m = n - d
          · rw [ite_eq_left hm]
          · have hne : m + d ≠ n := by omega
            rw [ite_eq_right hm, slow_count_block_zero N (slow_count_block_support N (hT m)).2.2 hne hv]
        _ = _ := Finset.sum_ite_eq' _ _ _
    · simp only [hd, false_and, ite_false]
      apply Finset.sum_eq_zero
      intro m _
      have hne : m + d ≠ n := by omega
      exact slow_count_block_zero N (slow_count_block_support N (hT m)).2.2 hne hv

/-- A jump of at most three stays in the prescribed seven-count window. -/
theorem slow_raise_shift (k d : ℕ) (N : Spectrum completedHilbert) (T : ℕ → Op completedHilbert)
    (hd : d ≤ 3) (hT : ∀ m : ℕ, N.P {((m+d : ℕ) : ℝ)} * T m * N.P {(m : ℝ)} = T m)
    (n : ℕ) (v : completedHilbert.E) (hv : N.P {(n : ℝ)} v = v) :
    N.P (Icc ((n : ℝ) - 3) (n + 3)) ((slowRaise k d T + (slowRaise k d T).adjoint) v) =
      (slowRaise k d T + (slowRaise k d T).adjoint) v := by
  obtain ⟨hF, hR⟩ := slow_raise_slice k d N T hT n v hv
  have h₃ : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  have h₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [add_apply, hF, hR, map_add]
  congr 1
  · split
    · apply CutGrowth.widen (measurableSet_singleton (((n+d : ℕ) : ℝ))) measurableSet_Icc
      · apply singleton_subset_iff.mpr
        simp only [mem_Icc, Nat.cast_add]
        constructor <;> linarith
      · exact DFunLike.congr_fun (slow_count_block_support N (hT n)).1.1 v
    · exact map_zero _
  · split
    · rename_i hs
      have he : ((n - d : ℕ) : ℝ) + (d : ℝ) = n := by
        exact_mod_cast Nat.sub_add_cancel hs.1
      apply CutGrowth.widen (measurableSet_singleton (((n-d : ℕ) : ℝ))) measurableSet_Icc
      · apply singleton_subset_iff.mpr
        constructor <;> linarith
      · exact DFunLike.congr_fun (slow_count_block_support N (hT (n - d))).2.1 v
    · exact map_zero _

end QG.Scalar.Integration.RegisteredSplitting
