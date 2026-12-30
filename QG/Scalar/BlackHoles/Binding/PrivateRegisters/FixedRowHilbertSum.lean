import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! The actual fixed-row projection ranges and their complement form an
internal Hilbert sum. The coordinate maps are the original projections. -/

noncomputable section

open Filter ContinuousLinearMap QG.ScalarModel
open scoped InnerProductSpace Topology

namespace QG.Scalar.Binding

/-- A fixed projection given as the strong sum of mutually orthogonal row projections. -/
structure FixedRowHilbertSum (H : Hilbert) where
  fixed : Op H
  row : ℕ → Op H
  fixedProjection : IsStarProjection fixed
  rowProjection : ∀ i, IsStarProjection (row i)
  apart : Pairwise (fun i j => row i * row j = 0)
  rowFixed : ∀ i, row i * fixed = row i
  rowSum : ∀ v, HasSum (fun i => row i v) (fixed v)

namespace FixedRowHilbertSum

variable {H : Hilbert} (A : FixedRowHilbertSum H)

/-- `none` selects the complementary projection and `some i` selects row `i`. -/
def projection : Option ℕ → Op H
  | none => 1 - A.fixed
  | some i => A.row i

theorem isStarProjection : ∀ i, IsStarProjection (A.projection i)
  | none => A.fixedProjection.one_sub
  | some i => A.rowProjection i

/-- Each component is the range of its actual projection. -/
def component (i : Option ℕ) : Submodule ℂ H.E := (A.projection i).range

theorem component_closed (i : Option ℕ) : IsClosed (A.component i : Set H.E) :=
  (A.isStarProjection i).isIdempotentElem.isClosed_range

/-- Each range uses the inherited Hilbert structure. -/
abbrev block (i : Option ℕ) : Hilbert :=
  RowTableSpectrum.closedSubmoduleHilbert (A.component i) (A.component_closed i)

private instance componentComplete (i : Option ℕ) : CompleteSpace (A.component i) :=
  (A.block i).complete

private theorem projection_mul_of_ne {i j : Option ℕ} (hij : i ≠ j) :
    A.projection i * A.projection j = 0 := by
  have hrow (n : ℕ) : A.row n * (1 - A.fixed) = 0 := by
    rw [mul_sub, mul_one, A.rowFixed n, sub_self]
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      change (1 - A.fixed) * A.row j = 0
      simpa only [star_mul, star_zero, (A.rowProjection j).isSelfAdjoint.star_eq,
        A.fixedProjection.one_sub.isSelfAdjoint.star_eq] using congrArg star (hrow j)
  | some i =>
    cases j with
    | none => exact hrow i
    | some j => exact A.apart (fun h => hij (congrArg some h))

private theorem component_orthogonal {i j : Option ℕ} (hij : i ≠ j) :
    A.component i ⟂ A.component j := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change ⟪A.projection i u, A.projection j v⟫_ℂ = 0
  rw [← (A.projection i).adjoint_inner_right,
    show (A.projection i).adjoint = A.projection i from (A.isStarProjection i).isSelfAdjoint.star_eq]
  change ⟪u, (A.projection i * A.projection j) v⟫_ℂ = 0
  rw [A.projection_mul_of_ne hij, zero_apply, inner_zero_right]

private theorem internal : IsHilbertSum ℂ (fun i => A.component i)
    (fun i => (A.component i).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal (𝕜 := ℂ) A.component
    (OrthogonalFamily.of_pairwise fun _ _ => A.component_orthogonal) ?_
  let T := (⨆ i, A.component i).topologicalClosure
  have hle (i : Option ℕ) : A.component i ≤ T :=
    (le_iSup A.component i).trans (Submodule.le_topologicalClosure _)
  intro v _
  have hfixed : A.fixed v ∈ T := by
    have h := A.rowSum v
    change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, A.row i v) atTop (𝓝 (A.fixed v)) at h
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h
    exact Eventually.of_forall fun s => T.sum_mem fun i _ => hle (some i) ⟨v, rfl⟩
  have hrest : (1 - A.fixed) v ∈ T := hle none ⟨v, rfl⟩
  have hs := T.add_mem hrest hfixed
  change v ∈ T
  simpa only [sub_apply, show (1 : Op H) v = v from rfl, sub_add_cancel] using hs

/-- The ambient space in its complementary and row coordinates. -/
def coordinates : H.E ≃ₗᵢ[ℂ] lp (fun i : Option ℕ => (A.block i).E) 2 :=
  A.internal.linearIsometryEquiv

/-- Reconstruction from all coordinates converges in the ambient Hilbert norm. -/
theorem hasSum_coordinates (v : H.E) : HasSum (fun i => (A.coordinates v i).val) v := by
  have h := A.internal.hasSum_linearIsometryEquiv_symm (A.coordinates v)
  change HasSum (fun i => (A.coordinates v i).val) (A.coordinates.symm (A.coordinates v)) at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h

/-- A coordinate equals the action of its projection on the ambient vector. -/
theorem coordinates_apply (v : H.E) (i : Option ℕ) :
    (A.coordinates v i).val = A.projection i v := by
  apply HasSum.unique _ ((A.hasSum_coordinates v).mapL (A.projection i))
  have hfix : A.projection i (A.coordinates v i).val = (A.coordinates v i).val := by
    obtain ⟨w, hw⟩ := (A.coordinates v i).property
    rw [← hw]
    exact congrArg (fun P : Op H => P w) (A.isStarProjection i).isIdempotentElem
  rw [← hfix]
  apply hasSum_single i
  intro j hj
  obtain ⟨w, hw⟩ := (A.coordinates v j).property
  rw [← hw]
  exact congrArg (fun P : Op H => P w) (A.projection_mul_of_ne (Ne.symm hj))

@[simp] theorem coordinates_none (v : H.E) :
    (A.coordinates v none).val = (1 - A.fixed) v := A.coordinates_apply v none

@[simp] theorem coordinates_some (v : H.E) (i : ℕ) :
    (A.coordinates v (some i)).val = A.row i v := A.coordinates_apply v (some i)

/-- A vector supported in a single summand reconstructs to its ambient inclusion. -/
@[simp] theorem reconstruct_single (i : Option ℕ) (v : (A.block i).E) :
    A.coordinates.symm (lp.single 2 i v) = v.val :=
  A.internal.linearIsometryEquiv_symm_apply_single v

end FixedRowHilbertSum

end QG.Scalar.Binding
