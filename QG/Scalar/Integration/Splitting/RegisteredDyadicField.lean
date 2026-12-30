import QG.Scalar.Integration.Splitting.RegisteredFieldPatch
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! Field action and free decay for the installed dyadic composition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Fields Canonical.CellFrame

set_option autoImplicit false

/-- Both orientations of a unitary act on the same signed field families. -/
def FieldPair {c : Constants} (x : Realized c) (out : Bool) (U : Unitary x.H x.H) : Prop :=
  FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp U) ∧
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp U.symm)

/-- Field actions compose in the order of the unitaries, with the inverse
factors acting in reverse order. -/
theorem FieldPair.trans {c : Constants} {x : Realized c} {out : Bool}
    {U V : Unitary x.H x.H} (hU : FieldPair x out U) (hV : FieldPair x out V) :
    FieldPair x out (U.trans V) :=
  ⟨hV.1.mul hU.1, hU.2.mul hV.2⟩

/-- Composition preserves free decay of the differences from identity. -/
theorem decaysOnFree_trans {c : Constants} {x : Realized c} {U V : Unitary x.H x.H}
    (hU : decaysOnFree x (unitaryOp U - 1)) (hV : decaysOnFree x (unitaryOp V - 1)) :
    decaysOnFree x (unitaryOp (U.trans V) - 1) := by
  intro out v
  have h := ((V.continuous.tendsto 0).comp (hU out v)).add (hV out v)
  rw [map_zero, zero_add] at h
  refine h.congr fun t => ?_
  change V (U (x.F.free t v) - x.F.free t v) + (V (x.F.free t v) - x.F.free t v) =
    V (U (x.F.free t v)) - x.F.free t v
  rw [map_sub, sub_add_sub_cancel]

private theorem fieldPair_patch {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hMeas : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary x.H x.H) (A : ℕ → Unitary x.H x.H)
    (hOn : ∀ j v, Q (x.F.energy.P (J j) v) = A j (x.F.energy.P (J j) v))
    (hOff : ∀ v, Q (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v)
    (hReduce : ∀ j v, x.F.energy.P (J j) (A j v) = A j (x.F.energy.P (J j) v))
    (out : Bool) (hLocal : ∀ j, FieldPair x out (A j)) :
    FieldPair x out Q := by
  let P (j : ℕ) := x.F.energy.P (J j)
  have hInvReduce (j : ℕ) (v : x.H.E) :
      P j ((A j).symm v) = (A j).symm (P j v) := by
    apply (A j).injective
    rw [← hReduce j, (A j).apply_symm_apply, (A j).apply_symm_apply]
  have hInvOn (j : ℕ) (v : x.H.E) : Q.symm (P j v) = (A j).symm (P j v) := by
    apply Q.injective
    rw [Q.apply_symm_apply, ← hInvReduce j v, hOn, ← hReduce j, (A j).apply_symm_apply]
  have hInvOff (v : x.H.E) :
      Q.symm (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v := by
    apply Q.injective
    rw [Q.apply_symm_apply, hOff]
  exact ⟨fieldAction_patch x J hMeas hApart Q A hOn hOff out (fun j => (hLocal j).1),
    fieldAction_patch x J hMeas hApart Q.symm (fun j => (A j).symm) hInvOn hInvOff out
      (fun j => (hLocal j).2)⟩

private theorem dyadicSlab_fixes_complement {c : Constants} (x : Realized c) {B : ℝ}
    (hB : 0 < B) (U : Unitary x.H x.H) (v : x.H.E) :
    U (x.F.energy.P (⋃ j, rareReturn_outerDyadicSlab B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicSlab B j)ᶜ v := by
  have hCover := (rareReturn_outerDyadicSlab_laws hB).2.2.1
  have hEmpty : x.F.energy.P (∅ : Set ℝ) v = 0 :=
    (lawZero x.F.energy MeasurableSet.empty v).mp measure_empty
  rw [hCover, compl_univ, hEmpty, map_zero]

/-- The installed boundary followed by the installed slab carries both
signed field actions whenever the local maps and their inverses do. -/
theorem outerDyadic_field {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (U C : Unitary x.H x.H) (slab boundary : ℕ → Unitary x.H x.H)
    (hSlab : ∀ j v, U (x.F.energy.P (rareReturn_outerDyadicSlab B j) v) =
      slab j (x.F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      boundary j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hReduceI : ∀ j v, x.F.energy.P (rareReturn_outerDyadicSlab B j) (slab j v) =
      slab j (x.F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hReduceJ : ∀ j v, x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) (boundary j v) =
      boundary j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (out : Bool) (hI : ∀ j, FieldPair x out (slab j)) (hJ : ∀ j, FieldPair x out (boundary j)) :
    FieldPair x out (C.trans U) := by
  obtain ⟨hIMeas, hIApart, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJMeas, hJApart, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hU := fieldPair_patch x _ hIMeas hIApart U slab hSlab
    (dyadicSlab_fixes_complement x hB U) hReduceI out hI
  have hC := fieldPair_patch x _ hJMeas hJApart C boundary hOn hOff hReduceJ out hJ
  exact hC.trans hU

/-- The difference of the installed dyadic composition from the
identity decays along each signed free orbit. -/
theorem outerDyadic_free {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (U C : Unitary x.H x.H) (slab boundary : ℕ → Unitary x.H x.H)
    (hSlab : ∀ j v, U (x.F.energy.P (rareReturn_outerDyadicSlab B j) v) =
      slab j (x.F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C (x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      x.F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      boundary j (x.F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hI : ∀ j, decaysOnFree x (unitaryOp (slab j) - 1))
    (hJ : ∀ j, decaysOnFree x (unitaryOp (boundary j) - 1)) :
    decaysOnFree x (unitaryOp (C.trans U) - 1) := by
  obtain ⟨hIMeas, hIApart, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJMeas, hJApart, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hU := decaysOnFree_patch x _ hIMeas hIApart U slab hSlab
    (dyadicSlab_fixes_complement x hB U) hI
  have hC := decaysOnFree_patch x _ hJMeas hJApart C boundary hOn hOff hJ
  exact decaysOnFree_trans hC hU

end QG.Scalar.Integration.RegisteredSplitting
