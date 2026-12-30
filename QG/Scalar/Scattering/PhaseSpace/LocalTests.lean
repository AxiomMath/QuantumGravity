import QG.Canonical.Scattering

/-! Locality of additive properties of compactly supported continuous tests. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

theorem compact_test_induction {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    (P : (X → ℝ) → Prop) (hz : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (f : X → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (hl : ∀ x ∈ tsupport f, ∃ U ∈ 𝓝 x, ∀ g : X → ℝ,
      Continuous g → HasCompactSupport g → tsupport g ⊆ U → P g) : P f := by
  classical
  choose U hU hlocal using (fun x : tsupport f => hl x x.property)
  have hcover : tsupport f ⊆ ⋃ i : tsupport f, interior (U i) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨x, hx⟩)⟩
  obtain ⟨I, hI⟩ := hs.elim_finite_subcover _ (fun _ => isOpen_interior) hcover
  let V (i : I) : Set X := interior (U i.val)
  have hV : tsupport f ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ, _⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hs V (fun _ => isOpen_interior) (locallyFinite_of_finite _) hV
  let g (i : I) : X → ℝ := fun x => ρ i x * f x
  have hg (i : I) : P (g i) :=
    hlocal i.val _ ((ρ i).continuous.mul hc) hs.mul_left
      (tsupport_mul_subset_left.trans ((hρ i).trans interior_subset))
  have hsum (s : Finset I) : P (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ha _ _ (hg i) ih
  have heq : (∑ i : I, g i) = f := by
    funext x
    simp only [Finset.sum_apply, g, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport f
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  exact heq ▸ hsum Finset.univ

end QG.Scalar.Scattering
