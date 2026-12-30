import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralBandInput
import QG.Approximation.Symbols.Frames

/-! Gram normalization of the finite reciprocal list in real position L². -/

noncomputable section

open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open InnerProductSpace ScalarModel Approximation Submodule Boson Boson.Labels Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem grazingTT_linearIndependent_of_rawGram {I : Type} [Fintype I] (T : I → TT)
    {g : ℝ} (hg : 0 < g)
    (lower : ∀ a : I → ℝ,
      g * grazingSlotNorm a ≤ normAmp (fourierSlice (∑ i, a i • ((T i, 0) : Slice)))) :
    LinearIndependent ℝ T := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hs : (∑ j, a j • ((T j, 0) : Slice)) = 0 := by
    change (∑ j, a j • tensorSlot (T j)) = 0
    simpa only [map_sum, map_smul, map_zero] using congrArg tensorSlot ha
  have h := lower a
  rw [hs, fourierSlice_zero, normAmp_zero] at h
  have hsum : (∑ j, a j ^ 2) = 0 := by
    have hn : grazingSlotNorm a = 0 := by
      exact le_antisymm (nonpos_of_mul_nonpos_right h hg) (Real.sqrt_nonneg _)
    have hsqrt : (Real.sqrt (∑ j, a j ^ 2)) ^ 2 = 0 := by
      rw [← grazingSlotNorm, hn, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (a j))] at hsqrt
  have hi := Finset.single_le_sum (f := fun j => a j ^ 2)
    (s := Finset.univ) (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  rw [hsum] at hi
  by_contra hne
  exact (not_lt_of_ge hi) (sq_pos_of_ne_zero hne)

private theorem tensorSite_subset_of_mem_span {I : Type} [Fintype I] (T : I → TT)
    {O : Set Space3} (hO : IsClosed O) (support : ∀ j, tensorSite (T j) ⊆ O)
    {u : TT} (hu : u ∈ span ℝ (Set.range T)) : tensorSite u ⊆ O := by
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp hu
  apply Set.iUnion_subset
  intro i
  apply Set.iUnion_subset
  intro j
  apply closure_minimal _ hO
  intro y hy
  by_contra hyO
  have hz (k : I) : (T k).val i j y = 0 := by
    by_contra hn
    apply hyO
    exact support k (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, subset_closure hn⟩⟩)
  let eval : TT →ₗ[ℝ] ℝ :=
    { toFun := fun t => t.val i j y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : (∑ k, a k • eval (T k)) = eval u := by
    simpa only [map_sum, map_smul] using congrArg eval ha
  change u.val i j y ≠ 0 at hy
  apply hy
  change eval u = 0
  rw [← he]
  simp [eval, hz]

private theorem tensorSite_union_subset_of_span_le {I J : Type} [Fintype J]
    (T : I → TT) (U : J → TT) (h : span ℝ (Set.range T) ≤ span ℝ (Set.range U)) :
    (⋃ i, tensorSite (T i)) ⊆ ⋃ j, tensorSite (U j) := by
  apply Set.iUnion_subset
  intro i
  refine tensorSite_subset_of_mem_span U ?_ (fun j => Set.subset_iUnion (fun k => tensorSite (U k)) j)
    (h (subset_span (Set.mem_range_self i)))
  exact isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure

/-- The spatial support of the full finite bank is fixed by its real span. -/
theorem grazingTT_support_union_eq {I J : Type} [Fintype I] [Fintype J]
    (T : I → TT) (U : J → TT) (h : span ℝ (Set.range T) = span ℝ (Set.range U)) :
    (⋃ i, tensorSite (T i)) = ⋃ j, tensorSite (U j) :=
  Set.Subset.antisymm (tensorSite_union_subset_of_span_le T U h.le)
    (tensorSite_union_subset_of_span_le U T h.ge)

/-- Correct the prescribed finite bank in the real unweighted L² pairing.
The corrected tests remain within the same closed support, span and dimension. -/
theorem grazingTT_gramCorrected {I : Type} [Fintype I] (T : I → TT)
    (independent : LinearIndependent ℝ T)
    {O : Set Space3} (hO : IsClosed O) (support : ∀ i, tensorSite (T i) ⊆ O) :
    ∃ U : Fin (Fintype.card I) → TT,
      (∀ i j, flat (U i, 0) (U j, 0) = if i = j then 1 else 0) ∧
      span ℝ (Set.range U) = span ℝ (Set.range T) ∧
      (∀ i, tensorSite (U i) ⊆ O) ∧
      Module.finrank ℝ (span ℝ (Set.range U)) = Fintype.card I := by
  let J := inL2.toLinearMap.comp tensorSlot
  have hJ : Function.Injective J := inL2_injective.comp LinearMap.inl_injective
  let index := (Fintype.equivFin I).symm
  let raw := T ∘ index
  let v := gramSchmidtNormed ℝ (J ∘ raw)
  have hV : span ℝ (Set.range v) = (span ℝ (Set.range T)).map J := by
    calc
      _ = span ℝ (Set.range (J ∘ raw)) :=
        (span_gramSchmidtNormed_range (J ∘ raw)).trans (span_gramSchmidt ℝ _)
      _ = _ := by
        rw [map_span, ← Set.range_comp]
        change span ℝ (Set.range ((J ∘ T) ∘ index)) = span ℝ (Set.range (J ∘ T))
        rw [index.surjective.range_comp]
  have lifts (i : Fin (Fintype.card I)) : ∃ u : TT, J u = v i := by
    have h : v i ∈ span ℝ (Set.range v) := subset_span (Set.mem_range_self i)
    rw [hV] at h
    obtain ⟨u, _, hu⟩ := h
    exact ⟨u, hu⟩
  choose U hU using lifts
  have hJU : J ∘ U = v := funext hU
  have hraw : LinearIndependent ℝ raw := independent.comp index index.injective
  have hON : Orthonormal ℝ (J ∘ U) := by
    rw [hJU]
    exact gramSchmidtNormed_orthonormal (hraw.map' J (LinearMap.ker_eq_bot.mpr hJ))
  have hspan : span ℝ (Set.range U) = span ℝ (Set.range T) := by
    apply map_injective_of_injective hJ
    rw [map_span, ← Set.range_comp, hJU, hV]
  refine ⟨U, ?_, hspan, ?_, ?_⟩
  · intro i j
    rw [flat_eq_inner]
    exact orthonormal_iff_ite.mp hON i j
  · intro i
    apply tensorSite_subset_of_mem_span T hO support
    rw [← hspan]
    exact subset_span (Set.mem_range_self i)
  · rw [hspan]
    exact finrank_span_eq_card independent

end QG.Scalar.Laboratory.NativePilotAdmission
