import QG.Scalar.Integration.Splitting.RegisteredGroups

/-! Group action through the disjoint physical dyadic partition. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Scattering Fields
open private patch_approx from QG.Scalar.Integration.Splitting.RegisteredFieldPatch
open private fieldEnergy_family_norm_le from QG.Scalar.Scattering.LowerClock.FieldFamilyCut
open private dyadicSlab_fixes_complement from QG.Scalar.Integration.Splitting.RegisteredDyadicField

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem groupAction_patch {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary x.H x.H) (A : ℕ → Unitary x.H x.H)
    (hOn : ∀ j v, Q (x.F.energy.P (J j) v) = A j (x.F.energy.P (J j) v))
    (hOff : ∀ v, Q (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v)
    (out : Bool)
    (hLocal : ∀ j, FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp (A j))) :
    FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp Q) := by
  let E := x.F.energy
  let R := (⋃ j, J j)ᶜ
  have hR : MeasurableSet R := (MeasurableSet.iUnion hJ).compl
  have hPhase (phase : ℝ → Op x.H)
      (hMem : ∀ v, (fun t => phase t v) ∈ groupFamilies x)
      (hNorm : ∀ t v, ‖phase t v‖ ≤ ‖v‖)
      (hComm : ∀ {D : Set ℝ}, MeasurableSet D → ∀ t v, phase t (E.P D v) = E.P D (phase t v))
      (v : x.H.E) : (fun t => Q (phase t v)) ∈ fieldClose out (groupFamilies x) := by
    apply fieldClose_approx
    intro ε hε
    obtain ⟨s, hs⟩ := patch_approx x J hJ hApart v hε
    let w := E.P R v + ∑ j ∈ s, E.P (J j) v
    have hComp (t : ℝ) : Q (phase t (E.P R v)) = phase t (E.P R v) := by
      rw [hComm hR, hOff]
    have hCell (j : ℕ) (t : ℝ) :
        Q (phase t (E.P (J j) v)) = A j (phase t (E.P (J j) v)) := by
      rw [hComm (hJ j), hOn]
    have hRead : (fun t => Q (phase t w)) =
        (fun t => phase t (E.P R v)) + ∑ j ∈ s, fun t => A j (phase t (E.P (J j) v)) := by
      funext t
      simp only [w, map_add, map_sum, hComp, hCell, Pi.add_apply, Finset.sum_apply]
    have hw : (fun t => Q (phase t w)) ∈ fieldClose out (groupFamilies x) := by
      rw [hRead]
      exact (fieldClose out (groupFamilies x)).add_mem
        (fieldClose_base out (hMem (E.P R v)))
        (Submodule.sum_mem _ fun j _ => hLocal j _ (hMem (E.P (J j) v)))
    refine ⟨_, hw, Eventually.of_forall fun t => ?_⟩
    rw [← map_sub, Q.norm_map, ← map_sub]
    exact (hNorm t (v - w)).trans hs.le
  apply groupFamilies_action
  · apply FieldAction.families
    intro k e v
    exact hPhase (fun t => fieldSectorPhase x e.measurable t)
      (fun w => groupFamilies_field x (e.mem x w))
      (fun t w => fieldEnergy_family_norm_le x e w t)
      (fun hD t w => e.energy x hD w t) v
  · exact hPhase (fun t => x.F.free t) (groupFamilies_free x)
      (fun t v => (free_norm (x := x) t v).le)
      (fun hD t v => (delayFreeCommutation_of_energyProjection x hD t v).symm)

private theorem groupPair_patch {c : Constants} (x : Realized c) (J : ℕ → Set ℝ)
    (hMeas : ∀ j, MeasurableSet (J j)) (hApart : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary x.H x.H) (A : ℕ → Unitary x.H x.H)
    (hOn : ∀ j v, Q (x.F.energy.P (J j) v) = A j (x.F.energy.P (J j) v))
    (hOff : ∀ v, Q (x.F.energy.P (⋃ j, J j)ᶜ v) = x.F.energy.P (⋃ j, J j)ᶜ v)
    (hReduce : ∀ j v, x.F.energy.P (J j) (A j v) = A j (x.F.energy.P (J j) v))
    (out : Bool) (hLocal : ∀ j, GroupPair x out (A j)) : GroupPair x out Q := by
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
  exact ⟨groupAction_patch x J hMeas hApart Q A hOn hOff out (fun j => (hLocal j).1),
    groupAction_patch x J hMeas hApart Q.symm (fun j => (A j).symm) hInvOn hInvOff out
      (fun j => (hLocal j).2)⟩

/-- The installed boundary followed by the installed slab acts on the
group families in both orientations. -/
theorem outerDyadic_group {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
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
    (out : Bool) (hI : ∀ j, GroupPair x out (slab j)) (hJ : ∀ j, GroupPair x out (boundary j)) :
    GroupPair x out (C.trans U) := by
  obtain ⟨hIMeas, hIApart, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJMeas, hJApart, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hU := groupPair_patch x _ hIMeas hIApart U slab hSlab
    (dyadicSlab_fixes_complement x hB U) hReduceI out hI
  have hC := groupPair_patch x _ hJMeas hJApart C boundary hOn hOff hReduceJ out hJ
  exact hC.trans hU

end QG.Scalar.Integration.RegisteredSplitting
