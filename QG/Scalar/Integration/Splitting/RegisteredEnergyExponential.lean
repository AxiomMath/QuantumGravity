import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSlabStone
import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

/-! Install bounded exponentials on disjoint laboratory energy windows. -/

noncomputable section

open MeasureTheory Set NormedSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields
open Scattering.BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local instance energyExponentialsRat {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

/-- At any real time, the installed unitary agrees with the given
exponential on each energy window and fixes the complement. -/
theorem exists_energy_exponential {H : Hilbert} (E : Spectrum H) (J : ℕ → Set ℝ)
    (hJ : ∀ j, MeasurableSet (J j))
    (hDisjoint : Pairwise (fun i j => Disjoint (J i) (J j)))
    (K : ℕ → Op H) (hK : ∀ j, IsSelfAdjoint (K j))
    (hSupport : ∀ j, E.P (J j) * K j * E.P (J j) = K j) (t : ℝ) :
    ∃ U : Unitary H H,
      (∀ v, U (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
      ∀ j v, U (E.P (J j) v) = (exponentialGroup (K j) (hK j)).U t (E.P (J j) v) := by
  let D := ⋃ j, J j
  let B : ℕ → Set ℝ
    | 0 => Dᶜ
    | j+1 => J j
  have hB : ∀ j, MeasurableSet (B j)
    | 0 => (MeasurableSet.iUnion hJ).compl
    | j+1 => hJ j
  have hBD : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hc hj => hc (subset_iUnion J j hj))
    · exact Set.disjoint_left.mpr (fun _ hi hc => hc (subset_iUnion J i hi))
    · exact hDisjoint (fun hij => h (congrArg Nat.succ hij))
  have hCover : (⋃ j, B j) = univ := by
    refine Set.eq_univ_iff_forall.mpr (fun e => ?_)
    by_cases he : e ∈ D
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨j+1, hj⟩
    · exact Set.mem_iUnion.mpr ⟨0, he⟩
  let F : ℕ → Op H
    | 0 => 0
    | j+1 => K j
  have hF : ∀ j, IsSelfAdjoint (F j)
    | 0 => IsSelfAdjoint.zero (Op H)
    | j+1 => hK j
  obtain ⟨_, U, _, _, hOn, _⟩ := rareReturn_outer_slab_stone E B hB hBD hCover F hF
  have hProj (j : ℕ) (v : H.E) : E.P (B j) (E.P (B j) v) = E.P (B j) v :=
    outer_projection_of_subset E (hB j) (hB j) Subset.rfl v
  refine ⟨U t, ?_, ?_⟩
  · intro v
    change U t (E.P (B 0) v) = E.P (B 0) v
    simpa only [F, mul_zero, zero_mul, smul_zero, exp_zero, one_apply_eq_self] using
      hOn t 0 _ (hProj 0 v)
  · intro j v
    change U t (E.P (B (j+1)) v) = _
    rw [hOn t (j+1) _ (hProj (j+1) v), exponentialGroup_apply]
    change exp (t • (Complex.I • (E.P (J j) * K j * E.P (J j)))) (E.P (J j) v) = _
    rw [hSupport j]

end QG.Scalar.Integration.RegisteredSplitting
