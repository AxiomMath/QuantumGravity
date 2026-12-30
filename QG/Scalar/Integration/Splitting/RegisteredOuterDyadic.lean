import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
import QG.Scalar.Integration.Placement.RegisteredVacancyDyadic

/-! The signed boundary and diagonal slab groups install one dyadic
operator with the compression, energy and fixed-vector laws. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

variable {c : Constants}

/-- The installed slab and boundary compressions identify the same
operator that fixes the low-energy, low-count and high-leg inputs. -/
theorem outerDyadic_of_closed_groups {B : ℝ} (hB : 0 < B)
    (Z : ℕ → Spectrum completedHilbert) (W : ℕ → ℝ → Unitary completedHilbert completedHilbert)
    (hStone : ∀ j, Stone (Z j) (W j))
    (hLaw : ∀ j s t v, W j s (W j t v) = W j (s + t) v)
    (hCont : ∀ j (v : completedHilbert.E), Continuous fun t => W j t v)
    (hReduce : ∀ j t v, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) (W j t v) =
      W j t ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hOffSlab : ∀ j t v, (base c).F.energy.P (rareReturn_outerDyadicSlab B j) v = 0 → W j t v = v)
    (hZero : ∀ v, (base c).F.energy.P (Iio B) v = v → Graph (Z 0).operator v 0)
    (GFull GDiag : ℕ → Spectrum completedHilbert)
    (full diag : ℕ → ℝ → Unitary completedHilbert completedHilbert)
    (tFull tDiag : ℕ → ℝ)
    (hFullStone : ∀ j, Stone (GFull j) (full j))
    (hDiagStone : ∀ j, Stone (GDiag j) (diag j))
    (hFullReduce : ∀ j v, (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) (full j (tFull j) v) =
      full j (tFull j) ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hDiagReduce : ∀ j v, (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) (diag j (tDiag j) v) =
      diag j (tDiag j) ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))
    (hSlab : ∀ j, (∀ v, finiteCount (base c) 4 v → Graph (Z j).operator v 0) ∧
      (∀ (d : ℕ) v, HighLegs c v → boundedEnergy (base c) d v → finiteCount (base c) d v →
        Graph (Z j).operator v 0))
    (hFull : ∀ j, (∀ v, finiteCount (base c) 4 v → Graph (GFull j).operator v 0) ∧
      (∀ (d : ℕ) v, HighLegs c v → boundedEnergy (base c) d v → finiteCount (base c) d v →
        Graph (GFull j).operator v 0))
    (hDiag : ∀ j, (∀ v, finiteCount (base c) 4 v → Graph (GDiag j).operator v 0) ∧
      (∀ (d : ℕ) v, HighLegs c v → boundedEnergy (base c) d v → finiteCount (base c) d v →
        Graph (GDiag j).operator v 0)) (t : ℝ) :
    let I := rareReturn_outerDyadicSlab B
    let J := rareReturn_outerDyadicBoundaryWindow B
    ∃ (G : Spectrum completedHilbert) (U : ℝ → Unitary completedHilbert completedHilbert)
        (C : Unitary completedHilbert completedHilbert), Stone G U ∧
      (∀ j v w, (base c).F.energy.P (I j) v = v → (Graph G.operator v w ↔ Graph (Z j).operator v w)) ∧
      (∀ v, C ((base c).F.energy.P (⋃ j, J j)ᶜ v) = (base c).F.energy.P (⋃ j, J j)ᶜ v) ∧
      (∀ j v, C ((base c).F.energy.P (J j) v) = diag j (tDiag j) (full j (tFull j) ((base c).F.energy.P (J j) v))) ∧
      let V := C.trans (U t)
      (∀ v, boundedEnergy (base c) (B / 2) v → V v = v ∧ V.symm v = v) ∧
      (∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
        boundedEnergy (base c) (3 * d) (V v) ∧ boundedEnergy (base c) (3 * d) (V.symm v)) ∧
      GraphControl (base c).F.energy V ∧ GraphControl (base c).F.energy V.symm ∧
      (∀ v, finiteCount (base c) 4 v → V v = v ∧ V.symm v = v) ∧
      ∀ v, HighLegs c v → V v = v ∧ V.symm v = v := by
  intro I J
  have hE : (base c).F.energy.nonnegative := (elementaryBoundary c).free.positive
  obtain ⟨G, U, C, hU, hGraph, hCOff, hCOn, hLow, hTransfer, hForward, hBackward⟩ :=
    rareReturn_outer_dyadic_of_closed_groups (base c).F.energy hE hB Z W hStone hLaw hCont hReduce hOffSlab
      hZero (fun j => full j (tFull j)) (fun j => diag j (tDiag j)) hFullReduce hDiagReduce t
  refine ⟨G, U, C, hU, hGraph, hCOff, hCOn, hLow, hTransfer, hForward, hBackward, ?_, ?_⟩
  · intro v hv
    exact rareReturn_outer_dyadic_low_count (x := base c) hB hU Z C
      (fun j => full j (tFull j)) (fun j => diag j (tDiag j)) hGraph
      (fun j u hu _ => (hSlab j).1 u hu) hCOff hCOn
      (fun j u hu _ => (rareReturn_outer_stone_fixes_kernel (hFullStone j)
        ((hFull j).1 u hu) (tFull j)).1)
      (fun j u hu _ => (rareReturn_outer_stone_fixes_kernel (hDiagStone j)
        ((hDiag j).1 u hu) (tDiag j)).1) t hv
  · intro v hv
    exact hv.dyadic_fixes_of_finite_kernels hB Z U hU C GFull GDiag full diag tFull tDiag
      hFullStone hDiagStone hGraph hCOff hCOn
      (fun j => (hSlab j).2) (fun j => (hFull j).2) (fun j => (hDiag j).2) t

end QG.Scalar.Integration.RegisteredSplitting
