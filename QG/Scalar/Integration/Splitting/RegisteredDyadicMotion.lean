import QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
import QG.Scalar.Integration.Splitting.RegisteredSplittingMotion
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Physical motion of the installed dyadic correction followed by the slab evolution. -/

noncomputable section

open MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private exponentialGroup_stone_graph exponentialGroup_reduces_of_compression from
  QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
open BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)

set_option autoImplicit false

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

/-- The installed Stone graph identifies the evolution on a reducing slab. -/
theorem outerDyadic_slab_apply_of_graph {H : Hilbert} {Z G : Spectrum H}
    {W U : ℝ → Unitary H H} (hW : Stone Z W) (hU : Stone G U) (P : Op H)
    (hP : ∀ v, P (P v) = P v) (hReduce : ∀ s v, P (W s v) = W s (P v))
    (hGraph : ∀ v w, P v = v → (Graph G.operator v w ↔ Graph Z.operator v w))
    (t : ℝ) (v : H.E) : U t (P v) = W t (P v) := by
  have hIntertwine (a b : H.E) (h : Graph Z.operator a b) :
      Graph G.operator (P a) ((1 : ℝ) • P b) := by
    rw [one_smul]
    apply (hGraph (P a) (P b) (hP a)).mpr
    apply (hW.2 (P a) (P b)).mp
    have hDeriv := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hW.2 a b).mpr h)
    change HasDerivAt (fun s : ℝ => P (W s a)) (P (Complex.I • b)) 0 at hDeriv
    simpa only [hReduce, map_smul] using hDeriv
  simpa only [one_mul, hReduce] using (stone_group_intertwines hW hU P 1 hIntertwine t v).symm

private theorem projected_pieces_commute {H : Hilbert} (E : Spectrum H)
    (J : ℕ → Set ℝ) (hJ : ∀ j, MeasurableSet (J j))
    (hDisjoint : Pairwise fun i j => Disjoint (J i) (J j))
    (Q : Unitary H H) (R : H.E ≃ₗᵢ[ℝ] H.E)
    (hProject : ∀ D, MeasurableSet D → Function.Commute (E.P D) R)
    (A : ℕ → H.E → H.E) (hLocal : ∀ j, Function.Commute (A j) R)
    (hOn : ∀ j v, Q (E.P (J j) v) = A j (E.P (J j) v))
    (hOff : ∀ v, Q (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) :
    Function.Commute Q R := by
  let D := ⋃ j, J j
  have hD : MeasurableSet D := MeasurableSet.iUnion hJ
  let Qℝ := (unitaryOp Q).restrictScalars ℝ
  let Rℝ := R.toLinearIsometry.toContinuousLinearMap
  have hOnUnion (v : H.E) : Q (R (E.P D v)) = R (Q (E.P D v)) := by
    have hSum := E.add J hJ hDisjoint v
    exact ((hSum.mapL Rℝ).mapL Qℝ).unique
      (((hSum.mapL Qℝ).mapL Rℝ).congr_fun fun j => by
        change Q (R (E.P (J j) v)) = R (Q (E.P (J j) v))
        calc
          Q (R (E.P (J j) v)) = Q (E.P (J j) (R v)) := congrArg Q (hProject _ (hJ j) v).symm
          _ = A j (E.P (J j) (R v)) := hOn j (R v)
          _ = R (Q (E.P (J j) v)) := by rw [hProject _ (hJ j) v, hLocal j, hOn])
  have hOnComplement (v : H.E) : Q (R (E.P Dᶜ v)) = R (Q (E.P Dᶜ v)) := by
    rw [← hProject Dᶜ hD.compl v, hOff, hOff, hProject Dᶜ hD.compl v]
  intro v
  rw [← outer_projection_compl E hD v]
  simp only [map_add, hOnUnion, hOnComplement]

variable {c : Constants}

private theorem outerDyadic_preserves_of_readback {B : ℝ} (hB : 0 < B)
    (U C : Unitary completedHilbert completedHilbert)
    (slab full diag : ℕ → completedHilbert.E → completedHilbert.E)
    (hSlab : ∀ j v, U ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v) =
      slab j ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v, C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      diag j (full j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (hLow : ∀ v, boundedEnergy (base c) (B / 2) v → (C.trans U) v = v)
    (hSlabMotion : ∀ j (M : RadialMotion), Function.Commute (slab j) (M.act (base c)))
    (hFullMotion : ∀ j (M : RadialMotion), Function.Commute (full j) (M.act (base c)))
    (hDiagMotion : ∀ j (M : RadialMotion), Function.Commute (diag j) (M.act (base c))) :
    Preserves (base c) (C.trans U) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  refine ⟨hLow _ ?_, ?_⟩
  · have hVac : E.P {0} (base c).F.o = (base c).F.o :=
      projectGround _ _ (vacuum_energy (base c).F)
    have hSub : ({0} : Set ℝ) ⊆ Iic (B / 2) :=
      singleton_subset_iff.mpr (mem_Iic.mpr (half_pos hB).le)
    change E.P (Iic (B / 2)) (base c).F.o = (base c).F.o
    simpa only [hVac] using outer_projection_of_subset E (measurableSet_singleton _)
      measurableSet_Iic hSub (base c).F.o
  intro M
  rw [← funext (M.realAction_apply (base c))]
  let R : completedHilbert.E ≃ₗᵢ[ℝ] completedHilbert.E := M.realAction (base c)
  have hR : (R : completedHilbert.E → completedHilbert.E) = M.act (base c) :=
    funext (M.realAction_apply (base c))
  have hProject (D : Set ℝ) (hD : MeasurableSet D) : Function.Commute (E.P D) R := by
    rw [hR]
    exact M.energy_commute (x := base c) hD
  obtain ⟨hI, hDisjointI, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hDisjointJ, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hU : Function.Commute U R := by
    refine projected_pieces_commute E _ hI hDisjointI U R hProject slab ?_ hSlab ?_
    · intro j
      rw [hR]
      exact hSlabMotion j M
    · intro v
      have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
      rw [hCover, compl_univ, hEmpty, map_zero]
  have hC : Function.Commute C R := by
    refine projected_pieces_commute E _ hJ hDisjointJ C R hProject (fun j v => diag j (full j v))
      ?_ hOn hOff
    intro j
    rw [hR]
    exact (hDiagMotion j M).comp_left (hFullMotion j M)
  exact hU.comp_left hC

/-- Add physical motion to the witnesses returned by `outerDyadic_of_closed_groups`
using commutation of the local actions at their installed dates. -/
theorem outerDyadic_preserves_of_closed_groups {B : ℝ} (hB : 0 < B)
    {Z : ℕ → Spectrum completedHilbert} {W : ℕ → ℝ → Unitary completedHilbert completedHilbert}
    (hStone : ∀ j, Stone (Z j) (W j))
    (hReduce : ∀ j s v, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) (W j s v) =
      W j s ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v))
    {G : Spectrum completedHilbert} {U : ℝ → Unitary completedHilbert completedHilbert}
    {C : Unitary completedHilbert completedHilbert} (hU : Stone G U) (t : ℝ)
    (full diag : ℕ → Unitary completedHilbert completedHilbert)
    (hGraph : ∀ j v w, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Graph (Z j).operator v w))
    (hOff : ∀ v, C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      diag j (full j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (hLow : ∀ v, boundedEnergy (base c) (B / 2) v → (C.trans (U t)) v = v)
    (hSlabMotion : ∀ j (M : RadialMotion), Function.Commute (W j t) (M.act (base c)))
    (hFullMotion : ∀ j (M : RadialMotion), Function.Commute (full j) (M.act (base c)))
    (hDiagMotion : ∀ j (M : RadialMotion), Function.Commute (diag j) (M.act (base c))) :
    Preserves (base c) (C.trans (U t)) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  refine outerDyadic_preserves_of_readback hB (U t) C (fun j => W j t) (fun j => full j)
    (fun j => diag j) (fun j => ?_) hOff hOn hLow hSlabMotion hFullMotion hDiagMotion
  exact outerDyadic_slab_apply_of_graph (hStone j) hU (E.P (rareReturn_outerDyadicSlab B j))
    (outer_projection_of_subset E (hI j) (hI j) Subset.rfl) (hReduce j) (hGraph j) t

/-- The bounded installation uses the slab and full exponentials at `t`
and the diagonal boundary exponential at `-t`. -/
theorem outerDyadic_preserves_of_bounded {B : ℝ} (hB : 0 < B)
    (Kslab full diag : ℕ → Op completedHilbert)
    (hSlab : ∀ j, IsSelfAdjoint (Kslab j) ∧
      let P : Op completedHilbert := (base c).F.energy.P (rareReturn_outerDyadicSlab B j)
      P * Kslab j * P = Kslab j)
    {G : Spectrum completedHilbert} {U : ℝ → Unitary completedHilbert completedHilbert}
    {C : Unitary completedHilbert completedHilbert} (hU : Stone G U) (t : ℝ)
    (hGraph : ∀ j v w, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) v = v →
      (Graph G.operator v w ↔ Kslab j v = w))
    (hOff : ∀ v, C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
      (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j v, C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
      exp ((-t) • (Complex.I • diag j))
        (exp (t • (Complex.I • full j)) ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v)))
    (hLow : ∀ v, boundedEnergy (base c) (B / 2) v → (C.trans (U t)) v = v)
    (hSlabMotion : ∀ j (M : RadialMotion), Function.Commute
      (exp (t • (Complex.I • Kslab j)) : Op completedHilbert) (M.act (base c)))
    (hFullMotion : ∀ j (M : RadialMotion), Function.Commute
      (exp (t • (Complex.I • full j)) : Op completedHilbert) (M.act (base c)))
    (hDiagMotion : ∀ j (M : RadialMotion), Function.Commute
      (exp ((-t) • (Complex.I • diag j)) : Op completedHilbert) (M.act (base c))) :
    Preserves (base c) (C.trans (U t)) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  refine outerDyadic_preserves_of_readback hB (U t) C
    (fun j v => (exp (t • (Complex.I • Kslab j)) : Op completedHilbert) v)
    (fun j v => (exp (t • (Complex.I • full j)) : Op completedHilbert) v)
    (fun j v => (exp ((-t) • (Complex.I • diag j)) : Op completedHilbert) v)
    ?_ hOff hOn hLow hSlabMotion hFullMotion hDiagMotion
  intro j v
  obtain ⟨Z, hZ, hZGraph⟩ := exponentialGroup_stone_graph (Kslab j) (hSlab j).1
  let P := E.P (rareReturn_outerDyadicSlab B j)
  have hP := outer_projection_of_subset E (hI j) (hI j) Subset.rfl
  have hReduce := exponentialGroup_reduces_of_compression E (hI j) (hSlab j).1 (hSlab j).2
  have hRead := outerDyadic_slab_apply_of_graph hZ hU P hP hReduce
    (fun a b ha => (hGraph j a b ha).trans (hZGraph a b).symm) t v
  exact hRead.trans (exponentialGroup_apply (Kslab j) (hSlab j).1 t _)

end QG.Scalar.Integration.RegisteredSplitting
