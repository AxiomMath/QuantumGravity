import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Gram–Schmidt and measurable enumeration for parameterized real Hilbert subspaces. -/

noncomputable section
open Set MeasureTheory TopologicalSpace InnerProductSpace
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering

section MeasurableGramSchmidt

variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem measurable_gramSchmidt_real {v : A → ℕ → H}
    (hv : ∀ n, Measurable (fun x => v x n)) (n : ℕ) :
    Measurable (fun x => gramSchmidt ℝ (v x) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp_rw [eq_sub_of_add_eq (gramSchmidt_def'' ℝ (v _) n).symm]
    exact (hv n).sub (Finset.measurable_sum _ fun i hi =>
      let h := ih i (Finset.mem_Iio.mp hi)
      ((h.inner (hv n)).div (h.norm.pow_const 2)).smul h)

theorem measurable_gramSchmidtNormed_real {v : A → ℕ → H}
    (hv : ∀ n, Measurable (fun x => v x n)) (n : ℕ) :
    Measurable (fun x => gramSchmidtNormed ℝ (v x) n) :=
  let h := measurable_gramSchmidt_real hv n
  h.norm.inv.smul h

end MeasurableGramSchmidt

section Packing

variable {H : Type*} [NormedAddCommGroup H]

/-- Enumerate the nonzero columns in order, padding a finite sequence by zero. -/
def packColumns (u : ℕ → H) (j : ℕ) : H :=
  ∑' i, if u i ≠ 0 ∧ Nat.count (fun n => u n ≠ 0) i = j then u i else 0

theorem packColumns_of_count {u : ℕ → H} {i j : ℕ} (hi : u i ≠ 0)
    (hj : Nat.count (fun n => u n ≠ 0) i = j) : packColumns u j = u i := by
  unfold packColumns
  rw [tsum_eq_single i]
  · simp [hi, hj]
  · intro k hk
    exact ite_eq_right fun h =>
      hk (Nat.count_injective h.1 hi (h.2.trans hj.symm))

theorem packColumns_eq_zero {u : ℕ → H} {j : ℕ}
    (h : ¬ ∃ i, u i ≠ 0 ∧ Nat.count (fun n => u n ≠ 0) i = j) :
    packColumns u j = 0 := by
  unfold packColumns
  simp only [show ∀ i, ¬(u i ≠ 0 ∧ Nat.count (fun n => u n ≠ 0) i = j) from
    fun i hi => h ⟨i, hi⟩, ite_false, tsum_zero]

theorem packColumns_range_nonzero (u : ℕ → H) :
    Set.range (packColumns u) \ {0} = Set.range u \ {0} := by
  ext w
  simp only [mem_sdiff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl⟩, hw⟩
    by_cases h : ∃ i, u i ≠ 0 ∧ Nat.count (fun n => u n ≠ 0) i = j
    · obtain ⟨i, hi, hj⟩ := h
      exact ⟨⟨i, (packColumns_of_count hi hj).symm⟩, hw⟩
    · exact False.elim (hw (packColumns_eq_zero h))
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨⟨_, packColumns_of_count hi rfl⟩, hi⟩

theorem packColumns_span [InnerProductSpace ℝ H] (u : ℕ → H) :
    Submodule.span ℝ (Set.range (packColumns u)) = Submodule.span ℝ (Set.range u) := by
  have hspan (v : ℕ → H) :
      Submodule.span ℝ (Set.range v \ {0}) = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm (Submodule.span_mono sdiff_subset)
    apply Submodule.span_le.mpr
    intro y hy
    by_cases h : y = 0
    · subst y
      exact (Submodule.span ℝ (Set.range v \ {0})).zero_mem
    · exact Submodule.subset_span ⟨hy, h⟩
  rw [← hspan (packColumns u), packColumns_range_nonzero, hspan]

theorem packColumns_orthonormal [InnerProductSpace ℝ H] {u : ℕ → H}
    (hu : Orthonormal ℝ (fun i : {i // u i ≠ 0} => u i)) :
    Orthonormal ℝ (fun j : {j // packColumns u j ≠ 0} => packColumns u j) := by
  have hp (j : {j // packColumns u j ≠ 0}) :
      ∃ i : {i // u i ≠ 0}, Nat.count (fun n => u n ≠ 0) i = j := by
    by_contra! h
    apply j.property
    exact packColumns_eq_zero (fun ⟨i, hi, hj⟩ => h ⟨i, hi⟩ hj)
  choose i hi using hp
  have he (j : {j // packColumns u j ≠ 0}) : packColumns u j = u (i j) :=
    packColumns_of_count (i j).property (hi j)
  have hinj : Function.Injective i := by
    intro j k h
    apply Subtype.ext
    rw [← hi j, ← hi k, h]
  simp_rw [he]
  exact hu.comp i hinj

theorem packColumns_nonzero_of_infinite {u : ℕ → H}
    (h : (Set.ofPred fun i => u i ≠ 0).Infinite) (j : ℕ) : packColumns u j ≠ 0 := by
  have hn := Nat.nth_mem_of_infinite h j
  rwa [packColumns_of_count hn (Nat.count_nth_of_infinite h j)]

end Packing

section MeasurablePacking

variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private theorem measurable_columnCount {u : A → ℕ → H}
    (hu : ∀ i, Measurable (fun x => u x i)) (i : ℕ) :
    Measurable (fun x => Nat.count (fun n => u x n ≠ 0) i) := by
  induction i with
  | zero =>
    simp only [Nat.count_zero, measurable_const]
  | succ i hi =>
    simp only [Nat.count_succ]
    exact hi.add (Measurable.ite (measurableSet_eq_fun (hu i) measurable_const).compl
      measurable_const measurable_const)

variable [CompleteSpace H]

theorem measurable_packColumns {u : A → ℕ → H}
    (hu : ∀ i, Measurable (fun x => u x i)) (j : ℕ) :
    Measurable (fun x => packColumns (u x) j) := by
  classical
  unfold packColumns
  refine Measurable.tsum fun i => Measurable.ite ?_ (hu i) measurable_const
  exact (measurableSet_eq_fun (hu i) measurable_const).compl.inter
    (measurableSet_eq_fun (measurable_columnCount hu i) measurable_const)

end MeasurablePacking

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H]

/-- The nonzero columns obtained from a fixed dense sequence. A finite
dimensional range has trailing zero columns. -/
def projectedRealColumn (P : H →L[ℝ] H) (j : ℕ) : H :=
  packColumns (gramSchmidtNormed ℝ (fun n => P (denseSeq H n))) j

theorem measurable_projectedRealColumn {A : Type*} [MeasurableSpace A]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] {P : A → H →L[ℝ] H}
    (hP : ∀ v, Measurable (fun x => P x v)) (j : ℕ) :
    Measurable (fun x => projectedRealColumn (P x) j) :=
  measurable_packColumns (measurable_gramSchmidtNormed_real fun n => hP (denseSeq H n)) j

theorem projectedRealColumn_orthonormal (P : H →L[ℝ] H) :
    Orthonormal ℝ (fun i : {i // projectedRealColumn P i ≠ 0} => projectedRealColumn P i) :=
  packColumns_orthonormal (gramSchmidtNormed_orthonormal' _)

private theorem denseSeq_range_span (P : H →L[ℝ] H) :
    (Submodule.span ℝ (Set.range fun n => P (denseSeq H n))).topologicalClosure =
      P.range.topologicalClosure := by
  let K := (Submodule.span ℝ (Set.range fun n => P (denseSeq H n))).topologicalClosure
  have hc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hpre : closure (Set.range (denseSeq H)) ⊆ P ⁻¹' (K : Set H) :=
    closure_minimal (fun x ⟨n, hn⟩ => by
      rw [← hn]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n)))
      (hc.preimage P.continuous)
  apply le_antisymm (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  · apply Submodule.topologicalClosure_minimal _ ?_ hc
    rintro _ ⟨x, rfl⟩
    apply hpre
    rw [(denseRange_denseSeq H).closure_range]
    exact Set.mem_univ _
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl⟩

theorem projectedRealColumn_closedSpan (P : H →L[ℝ] H) (hP : IsClosed (P.range : Set H)) :
    (Submodule.span ℝ (Set.range (projectedRealColumn P))).topologicalClosure = P.range := by
  rw [show projectedRealColumn P = packColumns (gramSchmidtNormed ℝ (fun n => P (denseSeq H n))) from rfl,
    packColumns_span, span_gramSchmidtNormed_range, span_gramSchmidt,
    denseSeq_range_span, hP.submodule_topologicalClosure_eq]

/-- A countably infinite orthonormal witness inside the range suffices to
make every column selected from the dense sequence nonzero. -/
theorem projectedRealColumn_full_orthonormal (P : H →L[ℝ] H)
    (hP : IsClosed (P.range : Set H)) {w : ℕ → H} (hw : Orthonormal ℝ w)
    (hr : ∀ i, w i ∈ P.range) : Orthonormal ℝ (projectedRealColumn P) := by
  let a := gramSchmidtNormed ℝ (fun n => P (denseSeq H n))
  have ha : (Set.ofPred fun i => a i ≠ 0).Infinite := by
    intro hf
    let S := Submodule.span ℝ (Set.range a)
    have hs : (Set.range a).Finite := by
      apply (Set.Finite.insert 0 (hf.image a)).subset
      rintro _ ⟨i, rfl⟩
      by_cases h : a i = 0
      · simp [h]
      · exact Set.mem_insert_of_mem _ ⟨i, h, rfl⟩
    let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hs
    have hSP : S = P.range := by
      rw [← projectedRealColumn_closedSpan P hP]
      change S = (Submodule.span ℝ (Set.range (packColumns a))).topologicalClosure
      rw [packColumns_span, S.closed_of_finiteDimensional.submodule_topologicalClosure_eq]
    have hlin : LinearIndependent ℝ (fun i => (⟨w i, hSP ▸ hr i⟩ : S)) := by
      apply Orthonormal.linearIndependent
      apply S.subtypeₗᵢ.orthonormal_comp_iff.mp
      exact hw
    exact Module.Finite.not_linearIndependent_of_infinite _ hlin
  let i (n : ℕ) : {i // projectedRealColumn P i ≠ 0} :=
    ⟨n, packColumns_nonzero_of_infinite ha n⟩
  exact (projectedRealColumn_orthonormal P).comp i (fun _ _ h => congrArg Subtype.val h)

end Projection

end QG.Scalar.Scattering
