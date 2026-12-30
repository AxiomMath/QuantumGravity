import QG.Scalar.BlackHoles.Binding.Vacancies.Shift

/-! Construct the unilateral binding shift from the actual embeddings of its
head and successive copies of each complete source space. -/

noncomputable section

open ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Binding.BindingCopyShift

variable {H : Hilbert} {ι : Type} {source : ι → Hilbert}
  (embed : ℕ → ∀ i : ι, (source i).E →ₗᵢ[ℂ] H.E)

/-- The closed physical range of the copy at depth `j`. -/
abbrev copyRange (j : ℕ) (i : ι) : Submodule ℂ H.E := (embed j i).toLinearMap.range

private instance copyRangeComplete (j : ℕ) (i : ι) : CompleteSpace (copyRange embed j i) := by
  have h : IsClosed (copyRange embed j i : Set H.E) :=
    (embed j i).isometry.isUniformInducing.isComplete_range.isClosed
  exact h.completeSpace_coe

/-- The orthogonal projection onto the actual embedded copy. -/
def rangeProjection (j : ℕ) (i : ι) : Op H := (copyRange embed j i).starProjection

theorem rangeProjection_range (j : ℕ) (i : ι) :
    (rangeProjection embed j i).toLinearMap.range = copyRange embed j i :=
  Submodule.range_starProjection _

theorem rangeProjection_apply (j : ℕ) (i : ι) (u : (source i).E) :
    rangeProjection embed j i (embed j i u) = embed j i u :=
  Submodule.starProjection_eq_self_iff.mpr ⟨u, rfl⟩

theorem rangeProjection_eq_zero_iff (j : ℕ) (i : ι) (v : H.E) :
    rangeProjection embed j i v = 0 ↔ ∀ u : (source i).E, ⟪embed j i u, v⟫_ℂ = 0 := by
  rw [rangeProjection, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  constructor
  · exact fun h u => h _ ⟨u, rfl⟩
  · rintro h _ ⟨u, rfl⟩
    exact h u

private def copyEquiv (j : ℕ) (i : ι) :
    (source i).E ≃ₗᵢ[ℂ] (rangeProjection embed j i).toLinearMap.range :=
  (embed j i).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (rangeProjection_range embed j i).symm)

private theorem copyEquiv_apply (j : ℕ) (i : ι) (u : (source i).E) :
    (copyEquiv embed j i u).val = embed j i u := rfl

variable (orthogonal : OrthogonalFamily ℂ (fun p : ℕ × ι => (source p.2).E)
  (fun p => embed p.1 p.2))

include orthogonal in
/-- Package the closed ranges and the successor between embeddings of the same source. -/
def levels : ShiftLevels H ι where
  level := rangeProjection embed
  projection j i := by
    have h : IsStarProjection (rangeProjection embed j i) := isStarProjection_starProjection
    exact ⟨h.isSelfAdjoint, h.isIdempotentElem⟩
  apart := by
    intro p q hpq
    apply ContinuousLinearMap.ext
    intro v
    change (copyRange embed p.1 p.2).starProjection (rangeProjection embed q.1 q.2 v) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    rw [Submodule.mem_orthogonal]
    rintro w ⟨u, rfl⟩
    have hv : rangeProjection embed q.1 q.2 v ∈ copyRange embed q.1 q.2 := by
      rw [← rangeProjection_range]
      exact ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := hv
    rw [← hz]
    exact orthogonal hpq u z
  successor j i := (copyEquiv embed j i).symm.trans (copyEquiv embed (j + 1) i)

/-- On an embedded source vector the shift acts by the next copy of that vector. -/
theorem shift_embed (j : ℕ) (i : ι) (u : (source i).E) :
    (levels embed orthogonal).shift (embed j i u) = embed (j + 1) i u := by
  have h := (levels embed orthogonal).shift_successor j i (copyEquiv embed j i u)
  change (levels embed orthogonal).shift (copyEquiv embed j i u).val =
    (copyEquiv embed (j + 1) i ((copyEquiv embed j i).symm (copyEquiv embed j i u))).val at h
  simpa only [copyEquiv_apply, LinearIsometryEquiv.symm_apply_apply] using h

/-- The adjoint acts on successor copies by the exact backward shift. -/
theorem adjoint_embed_succ (j : ℕ) (i : ι) (u : (source i).E) :
    (levels embed orthogonal).shift.toContinuousLinearMap.adjoint (embed (j + 1) i u) = embed j i u := by
  have h := (levels embed orthogonal).adjoint_successor j i (copyEquiv embed (j + 1) i u)
  change (levels embed orthogonal).shift.toContinuousLinearMap.adjoint
    (copyEquiv embed (j + 1) i u).val =
    (copyEquiv embed j i ((copyEquiv embed (j + 1) i).symm (copyEquiv embed (j + 1) i u))).val at h
  simpa only [copyEquiv_apply, LinearIsometryEquiv.symm_apply_apply] using h

/-- The adjoint annihilates each embedded head. -/
theorem adjoint_embed_head (i : ι) (u : (source i).E) :
    (levels embed orthogonal).shift.toContinuousLinearMap.adjoint (embed 0 i u) = 0 := by
  rw [← copyEquiv_apply embed 0 i u]
  exact (levels embed orthogonal).adjoint_head i (copyEquiv embed 0 i u)

private theorem shift_projected (j : ℕ) (i : ι) (v : H.E) :
    (levels embed orthogonal).move j i v =
      (levels embed orthogonal).shift (rangeProjection embed j i v) := by
  exact ((levels embed orthogonal).shift_successor j i
    ⟨rangeProjection embed j i v, ⟨v, rfl⟩⟩).symm

/-- If the same source action intertwines every copy, commutation with the level
projections is enough to verify the full local shift interface. -/
theorem localIntertwining (T : H.E → H.E) (R : ∀ i, (source i).E → (source i).E)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u))
    (commutes : ∀ j i v, rangeProjection embed j i (T v) = T (rangeProjection embed j i v)) :
    (levels embed orthogonal).LocalIntertwining T := by
  intro j i v
  refine ⟨commutes j i v, ?_⟩
  rw [shift_projected, shift_projected, commutes]
  have hm : rangeProjection embed j i v ∈ copyRange embed j i := by
    rw [← rangeProjection_range]
    exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hm
  change embed j i u = _ at hu
  rw [← hu, intertwines j i, shift_embed, shift_embed, intertwines (j + 1) i]

private theorem projection_commutes_of_preserves (T : H.E →+ H.E) (j : ℕ) (i : ι)
    (holds : ∀ w ∈ copyRange embed j i, T w ∈ copyRange embed j i)
    (perp : ∀ w ∈ (copyRange embed j i)ᗮ, T w ∈ (copyRange embed j i)ᗮ) (v : H.E) :
    rangeProjection embed j i (T v) = T (rangeProjection embed j i v) := by
  let K := copyRange embed j i
  change K.starProjection (T v) = T (K.starProjection v)
  refine Submodule.eq_starProjection_of_mem_orthogonal (holds _ ?_) ?_
  · exact (K.orthogonalProjectionOnto v).property
  · rw [← map_sub]
    exact perp _ (K.sub_starProjection_mem_orthogonal v)

/-- Projection commutation follows from preservation of inner-product zero and
surjectivity on the common source of each embedding. This includes an antiunitary. -/
theorem projection_commutes_of_inner_zero (T : H.E →+ H.E)
    (R : ∀ i, (source i).E → (source i).E) (onto : ∀ i, Function.Surjective (R i))
    (inner_zero : ∀ v w, ⟪v, w⟫_ℂ = 0 → ⟪T v, T w⟫_ℂ = 0)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) (j : ℕ) (i : ι) (v : H.E) :
    rangeProjection embed j i (T v) = T (rangeProjection embed j i v) := by
  refine projection_commutes_of_preserves embed T j i ?_ ?_ v
  · rintro _ ⟨u, rfl⟩
    exact ⟨R i u, (intertwines j i u).symm⟩
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    rintro _ ⟨u, rfl⟩
    obtain ⟨z, rfl⟩ := onto i u
    change ⟪embed j i (R i z), T w⟫_ℂ = 0
    rw [← intertwines j i]
    exact inner_zero _ _ (hw _ ⟨z, rfl⟩)

/-- A self-adjoint operator preserving every copy also preserves its perpendicular complement. -/
theorem projection_commutes_of_selfAdjoint (T : Op H) (hT : IsSelfAdjoint T)
    (R : ∀ i, (source i).E → (source i).E)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) (j : ℕ) (i : ι) (v : H.E) :
    rangeProjection embed j i (T v) = T (rangeProjection embed j i v) := by
  refine projection_commutes_of_preserves embed T.toLinearMap.toAddMonoidHom j i ?_ ?_ v
  · rintro _ ⟨u, rfl⟩
    exact ⟨R i u, (intertwines j i u).symm⟩
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    rintro z ⟨u, rfl⟩
    change ⟪embed j i u, T w⟫_ℂ = 0
    rw [← T.adjoint_inner_left, show T.adjoint = T from hT.star_eq, intertwines]
    exact hw _ ⟨R i u, rfl⟩

/-- Continuous additive actions with the same source action on every copy
intertwine the assembled shift when they preserve inner-product zero and their
restrictions to the sources are onto. -/
theorem shift_intertwines_of_inner_zero (T : H.E →+ H.E) (hT : Continuous T)
    (R : ∀ i, (source i).E → (source i).E) (onto : ∀ i, Function.Surjective (R i))
    (inner_zero : ∀ v w, ⟪v, w⟫_ℂ = 0 → ⟪T v, T w⟫_ℂ = 0)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) (v : H.E) :
    (levels embed orthogonal).shift (T v) = T ((levels embed orthogonal).shift v) :=
  (levels embed orthogonal).shift_intertwines T hT
    (localIntertwining embed orthogonal T R intertwines
      (projection_commutes_of_inner_zero embed T R onto inner_zero intertwines)) v

/-- The local symmetry interface for a unitary whose restrictions to the embedded
copies implement one source action per index. -/
theorem localIntertwining_of_unitary (T : Unitary H H)
    (R : ∀ i, (source i).E → (source i).E) (onto : ∀ i, Function.Surjective (R i))
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) :
    (levels embed orthogonal).LocalIntertwining T := by
  let U := T.toLinearEquiv.toLinearMap.toAddMonoidHom
  apply localIntertwining embed orthogonal T R intertwines
  apply projection_commutes_of_inner_zero embed U R onto ?_ intertwines
  intro v w h
  change ⟪T v, T w⟫_ℂ = 0
  rw [T.inner_map_map, h]

open private mateAddHom from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

/-- The local real-mate interface uses its actual conjugate inner-product law. -/
theorem localIntertwining_of_mate {hbar : ℝ} {F : Fock H hbar} (M : Symmetries F)
    (R : ∀ i, (source i).E → (source i).E) (onto : ∀ i, Function.Surjective (R i))
    (intertwines : ∀ j i u, M.mate (embed j i u) = embed j i (R i u)) :
    (levels embed orthogonal).LocalIntertwining M.mate := by
  apply localIntertwining embed orthogonal M.mate R intertwines
  apply projection_commutes_of_inner_zero embed (mateAddHom M) R onto ?_ intertwines
  intro v w h
  change ⟪M.mate v, M.mate w⟫_ℂ = 0
  rw [M.anti, h, map_zero]

/-- The local interface for a common self-adjoint action on all copies. -/
theorem localIntertwining_of_selfAdjoint (T : Op H) (hT : IsSelfAdjoint T)
    (R : ∀ i, (source i).E → (source i).E)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) :
    (levels embed orthogonal).LocalIntertwining T :=
  localIntertwining embed orthogonal T R intertwines
    (projection_commutes_of_selfAdjoint embed T hT R intertwines)

/-- A common self-adjoint ambient action, such as a physical momentum cut,
commutes with the shift if it intertwines every embedding. -/
theorem shift_commutes_of_selfAdjoint (T : Op H) (hT : IsSelfAdjoint T)
    (R : ∀ i, (source i).E → (source i).E)
    (intertwines : ∀ j i u, T (embed j i u) = embed j i (R i u)) :
    Commute (levels embed orthogonal).shift.toContinuousLinearMap T := by
  have h := localIntertwining_of_selfAdjoint embed orthogonal T hT R intertwines
  exact (levels embed orthogonal).shift_commutes T fun j i =>
    ⟨ContinuousLinearMap.ext fun v => (h j i v).1, ContinuousLinearMap.ext fun v => (h j i v).2⟩

end QG.Scalar.Binding.BindingCopyShift
