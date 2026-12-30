import QG.Scalar.Scattering.Reserves.MeasurableRealBasis

/-! Gram–Schmidt and measurable enumeration for parameterized Hilbert subspaces. -/

noncomputable section
open Set MeasureTheory TopologicalSpace InnerProductSpace
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering

variable {𝕜 : Type*} [RCLike 𝕜]

section MeasurableGramSchmidt

variable {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem measurable_gramSchmidt_hilbert {v : A → ℕ → H}
    (hv : ∀ n, Measurable (fun x => v x n)) (n : ℕ) :
    Measurable (fun x => gramSchmidt 𝕜 (v x) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp_rw [eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 (v _) n).symm]
    exact (hv n).sub (Finset.measurable_sum _ fun i hi =>
      let h := ih i (Finset.mem_Iio.mp hi)
      ((h.inner (hv n)).div ((RCLike.continuous_ofReal.measurable.comp h.norm).pow_const 2)).smul h)

theorem measurable_gramSchmidtNormed_hilbert {v : A → ℕ → H}
    (hv : ∀ n, Measurable (fun x => v x n)) (n : ℕ) :
    Measurable (fun x => gramSchmidtNormed 𝕜 (v x) n) :=
  let h := measurable_gramSchmidt_hilbert hv n
  ((RCLike.continuous_ofReal.measurable.comp h.norm).inv).smul h

end MeasurableGramSchmidt

section Packing

variable {H : Type*} [NormedAddCommGroup H]

theorem packColumns_span_hilbert [InnerProductSpace 𝕜 H] (u : ℕ → H) :
    Submodule.span 𝕜 (Set.range (packColumns u)) = Submodule.span 𝕜 (Set.range u) := by
  have hspan (v : ℕ → H) :
      Submodule.span 𝕜 (Set.range v \ {0}) = Submodule.span 𝕜 (Set.range v) := by
    apply le_antisymm (Submodule.span_mono sdiff_subset)
    apply Submodule.span_le.mpr
    intro y hy
    by_cases h : y = 0
    · subst y
      exact (Submodule.span 𝕜 (Set.range v \ {0})).zero_mem
    · exact Submodule.subset_span ⟨hy, h⟩
  rw [← hspan (packColumns u), packColumns_range_nonzero, hspan]

theorem packColumns_orthonormal_hilbert [InnerProductSpace 𝕜 H] {u : ℕ → H}
    (hu : Orthonormal 𝕜 (fun i : {i // u i ≠ 0} => u i)) :
    Orthonormal 𝕜 (fun j : {j // packColumns u j ≠ 0} => packColumns u j) := by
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

end Packing

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SeparableSpace H]

/-- The nonzero columns obtained from a fixed dense sequence. A finite
dimensional range has trailing zero columns. -/
def projectedHilbertColumn (P : H →L[𝕜] H) (j : ℕ) : H :=
  packColumns (gramSchmidtNormed 𝕜 (fun n => P (denseSeq H n))) j

theorem measurable_projectedHilbertColumn {A : Type*} [MeasurableSpace A]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] {P : A → H →L[𝕜] H}
    (hP : ∀ v, Measurable (fun x => P x v)) (j : ℕ) :
    Measurable (fun x => projectedHilbertColumn (P x) j) :=
  measurable_packColumns (measurable_gramSchmidtNormed_hilbert fun n => hP (denseSeq H n)) j

theorem projectedHilbertColumn_orthonormal (P : H →L[𝕜] H) :
    Orthonormal 𝕜 (fun i : {i // projectedHilbertColumn P i ≠ 0} => projectedHilbertColumn P i) :=
  packColumns_orthonormal_hilbert (gramSchmidtNormed_orthonormal' _)

private theorem denseSeq_range_span (P : H →L[𝕜] H) :
    (Submodule.span 𝕜 (Set.range fun n => P (denseSeq H n))).topologicalClosure =
      P.range.topologicalClosure := by
  let K := (Submodule.span 𝕜 (Set.range fun n => P (denseSeq H n))).topologicalClosure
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

theorem projectedHilbertColumn_closedSpan (P : H →L[𝕜] H) (hP : IsClosed (P.range : Set H)) :
    (Submodule.span 𝕜 (Set.range (projectedHilbertColumn P))).topologicalClosure = P.range := by
  rw [show projectedHilbertColumn P = packColumns (gramSchmidtNormed 𝕜 (fun n => P (denseSeq H n))) from rfl,
    packColumns_span_hilbert, span_gramSchmidtNormed_range, span_gramSchmidt,
    denseSeq_range_span, hP.submodule_topologicalClosure_eq]

/-- A countably infinite orthonormal witness inside the range suffices to
make every column selected from the dense sequence nonzero. -/
theorem projectedHilbertColumn_full_orthonormal (P : H →L[𝕜] H)
    (hP : IsClosed (P.range : Set H)) {w : ℕ → H} (hw : Orthonormal 𝕜 w)
    (hr : ∀ i, w i ∈ P.range) : Orthonormal 𝕜 (projectedHilbertColumn P) := by
  let a := gramSchmidtNormed 𝕜 (fun n => P (denseSeq H n))
  have ha : (Set.ofPred fun i => a i ≠ 0).Infinite := by
    intro hf
    let S := Submodule.span 𝕜 (Set.range a)
    have hs : (Set.range a).Finite := by
      apply (Set.Finite.insert 0 (hf.image a)).subset
      rintro _ ⟨i, rfl⟩
      by_cases h : a i = 0
      · simp [h]
      · exact Set.mem_insert_of_mem _ ⟨i, h, rfl⟩
    let : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 hs
    have hSP : S = P.range := by
      rw [← projectedHilbertColumn_closedSpan P hP]
      change S = (Submodule.span 𝕜 (Set.range (packColumns a))).topologicalClosure
      rw [packColumns_span_hilbert, S.closed_of_finiteDimensional.submodule_topologicalClosure_eq]
    have hlin : LinearIndependent 𝕜 (fun i => (⟨w i, hSP ▸ hr i⟩ : S)) := by
      apply Orthonormal.linearIndependent
      apply S.subtypeₗᵢ.orthonormal_comp_iff.mp
      exact hw
    exact Module.Finite.not_linearIndependent_of_infinite _ hlin
  let i (n : ℕ) : {i // projectedHilbertColumn P i ≠ 0} :=
    ⟨n, packColumns_nonzero_of_infinite ha n⟩
  exact (projectedHilbertColumn_orthonormal P).comp i (fun _ _ h => congrArg Subtype.val h)

end Projection

end QG.Scalar.Scattering
