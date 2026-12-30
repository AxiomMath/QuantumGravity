import QG.Scalar.BlackHoles.Binding.Vacancies.Shift

/-! Admitted levels and successors on the closed spans of the original slots. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding (ShiftLevels)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (IZ : Iso H H) (E : ℕ → ℕ → Set H.E)

private def slotSpace (d j : ℕ) : Submodule ℂ H.E :=
  (Submodule.span ℂ (E d j)).topologicalClosure

private instance slotSpaceProjection (d j : ℕ) : (slotSpace E d j).HasOrthogonalProjection := by
  let : CompleteSpace (slotSpace E d j) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

private def slotLevel (d j : ℕ) : Op H :=
  (slotSpace E d j).starProjection

private theorem slotLevel_range (d j : ℕ) : (slotLevel E d j).range = slotSpace E d j :=
  Submodule.range_starProjection _

private theorem slotLevel_apart
    (apart : Pairwise (fun a b : ℕ × ℕ => ∀ u ∈ E a.1 a.2, ∀ v ∈ E b.1 b.2, ⟪u,v⟫_ℂ = 0)) :
    Pairwise (fun a b : ℕ × ℕ => slotLevel E a.1 a.2 * slotLevel E b.1 b.2 = 0) := by
  intro a b hab
  have hSpan : Submodule.span ℂ (E b.1 b.2) ⟂ Submodule.span ℂ (E a.1 a.2) :=
    Submodule.isOrtho_span.mpr (apart hab.symm)
  have hClosed : slotSpace E b.1 b.2 ≤ (slotSpace E a.1 a.2)ᗮ := by
    change (Submodule.span ℂ (E b.1 b.2)).topologicalClosure ≤
      (Submodule.span ℂ (E a.1 a.2)).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    exact closure_minimal hSpan.le (Submodule.isClosed_orthogonal _)
  apply ContinuousLinearMap.ext
  intro v
  change (slotSpace E a.1 a.2).starProjection ((slotSpace E b.1 b.2).starProjection v) = 0
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (hClosed (Submodule.starProjection_apply_mem _ _))

private theorem slotSpace_image (step : ∀ d j, IZ '' E d j = E (d + 1) j) (d j : ℕ) :
    IZ '' (slotSpace E d j : Set H.E) = (slotSpace E (d + 1) j : Set H.E) := by
  change IZ '' closure (Submodule.span ℂ (E d j) : Set H.E) =
    closure (Submodule.span ℂ (E (d + 1) j) : Set H.E)
  rw [← IZ.isometry.isClosedEmbedding.closure_image_eq]
  apply congrArg closure
  change ((Submodule.span ℂ (E d j)).map IZ.toLinearMap : Set H.E) = _
  rw [Submodule.map_span]
  exact congrArg (fun s : Set H.E => (Submodule.span ℂ s : Set H.E)) (step d j)

private def slotSuccessor (step : ∀ d j, IZ '' E d j = E (d + 1) j) (d j : ℕ) :
    (slotLevel E d j).range ≃ₗᵢ[ℂ] (slotLevel E (d + 1) j).range := by
  let T := IZ.comp (slotLevel E d j).range.subtypeₗᵢ
  let successor : (slotLevel E d j).range →ₗᵢ[ℂ] (slotLevel E (d + 1) j).range :=
    { toLinearMap := T.toLinearMap.codRestrict _ fun u => by
        rw [slotLevel_range]
        change T u ∈ (slotSpace E (d + 1) j : Set H.E)
        rw [← slotSpace_image IZ E step d j]
        exact ⟨u.val, slotLevel_range E d j ▸ u.property, rfl⟩
      norm_map' := T.norm_map }
  apply LinearIsometryEquiv.ofSurjective successor
  intro v
  have hv : v.val ∈ IZ '' (slotSpace E d j : Set H.E) :=
    (slotSpace_image IZ E step d j).symm ▸ (slotLevel_range E (d + 1) j ▸ v.property)
  obtain ⟨u, hu, he⟩ := hv
  exact ⟨⟨u, (slotLevel_range E d j).symm ▸ hu⟩, Subtype.ext he⟩

/-- Use each original slot span as the range at its depth and dyad, and
restrict the given isometry to successive ranges. -/
def slotLevels {H : Hilbert} (IZ : Iso H H) (E : ℕ → ℕ → Set H.E)
    (apart : Pairwise (fun a b : ℕ × ℕ => ∀ u ∈ E a.1 a.2, ∀ v ∈ E b.1 b.2, ⟪u,v⟫_ℂ = 0))
    (step : ∀ d j, IZ '' E d j = E (d + 1) j) : ShiftLevels H ℕ where
  level := slotLevel E
  projection d j :=
    ⟨isSelfAdjoint_starProjection (slotSpace E d j), Submodule.isIdempotentElem_starProjection (slotSpace E d j)⟩
  apart := slotLevel_apart E apart
  successor := slotSuccessor IZ E step

variable (apart : Pairwise (fun a b : ℕ × ℕ => ∀ u ∈ E a.1 a.2, ∀ v ∈ E b.1 b.2, ⟪u,v⟫_ℂ = 0))
  (step : ∀ d j, IZ '' E d j = E (d + 1) j)

theorem slot_fixed_iff (d j : ℕ) (v : H.E) :
    (slotLevels IZ E apart step).level d j v = v ↔ v ∈ closure (Submodule.span ℂ (E d j) : Set H.E) :=
  Submodule.starProjection_eq_self_iff

theorem slot_move (d j : ℕ) (v : H.E) :
    (slotLevels IZ E apart step).move d j v = IZ ((slotLevels IZ E apart step).level d j v) := rfl

theorem slot_shift (d j : ℕ) (v : H.E) (hv : (slotLevels IZ E apart step).level d j v = v) :
    (slotLevels IZ E apart step).shift v = IZ v :=
  (slotLevels IZ E apart step).shift_successor d j ⟨v, ⟨v, hv⟩⟩

end QG.Scalar.Integration.RegisteredEmission
