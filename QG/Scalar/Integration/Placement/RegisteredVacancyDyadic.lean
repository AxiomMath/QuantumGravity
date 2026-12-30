import QG.Scalar.Integration.Placement.RegisteredVacancyGuards
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingOuterGuard

/-! Taking the closed generator limit on the high-leg support preserves
the assembled dyadic colour, including both boundary evolutions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {v : completedHilbert.E}

theorem HighLegs.numberProjection (hv : HighLegs c v) {I : Set ℝ} (hI : MeasurableSet I) :
    HighLegs c ((base c).F.number.P I v) := by
  classical
  intro n
  have hCount : ∀ᵐ k ∂volume,
      completedSectors.wave n ((base c).F.number.P I v) k =
        if (n : ℝ) ∈ I then completedSectors.wave n v k else 0 :=
    (base c).F.count I hI n v
  filter_upwards [hv n, hCount] with k hk hcut σ hσ
  apply hk σ
  intro hz
  apply hσ
  rw [hcut]
  split
  · exact hz
  · rfl

/-- The simultaneous energy and occupation cutoffs preserve high-leg
support and converge in norm to the original input. -/
theorem HighLegs.kernel_of_finite (hv : HighLegs c v) {G : Spectrum completedHilbert}
    (h : ∀ (d : ℕ) (u : completedHilbert.E), HighLegs c u →
      boundedEnergy (base c) d u → finiteCount (base c) d u → Graph G.operator u 0) :
    Graph G.operator v 0 := by
  let u (d : ℕ) : completedHilbert.E := (compressionInput (base c) d d v).val
  apply rareReturn_outer_generator_zero_of_limits (G := G) (vCut := u) (gCut := fun _ => 0)
    (collisionCore_project_tendsto (base c) v)
  · refine Eventually.of_forall fun d => h d (u d) ?_
      (compressionInput_energy (x := base c) d d v) (compressionInput_count (x := base c) d d v)
    exact (hv.numberProjection measurableSet_Iic).energyProjection measurableSet_Iic
  · exact Eventually.of_forall fun _ => rfl

/-- The physical slab and boundary kernels at finite cutoffs suffice
for the assembled colour and its adjoint at any signed date. -/
theorem HighLegs.dyadic_fixes_of_finite_kernels (hv : HighLegs c v)
    {B : ℝ} (hB : 0 < B) (Z : ℕ → Spectrum completedHilbert) {G : Spectrum completedHilbert}
    (U : ℝ → Unitary completedHilbert completedHilbert) (hU : Stone G U)
    (C : Unitary completedHilbert completedHilbert)
    (GFull GDiag : ℕ → Spectrum completedHilbert)
    (full diag : ℕ → ℝ → Unitary completedHilbert completedHilbert)
    (tFull tDiag : ℕ → ℝ)
    (hFullStone : ∀ j, Stone (GFull j) (full j)) (hDiagStone : ∀ j, Stone (GDiag j) (diag j))
    (hGraph : ∀ j (u w : completedHilbert.E),
      (base c).F.energy.P (rareReturn_outerDyadicSlab B j) u = u →
      (Graph G.operator u w ↔ Graph (Z j).operator u w))
    (hCOff : ∀ u : completedHilbert.E,
      C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ u) =
        (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ u)
    (hC : ∀ j (u : completedHilbert.E),
      C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) u) =
        diag j (tDiag j) (full j (tFull j)
          ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) u)))
    (hSlab : ∀ (j d : ℕ) (u : completedHilbert.E), HighLegs c u →
      boundedEnergy (base c) d u → finiteCount (base c) d u → Graph (Z j).operator u 0)
    (hFull : ∀ (j d : ℕ) (u : completedHilbert.E), HighLegs c u →
      boundedEnergy (base c) d u → finiteCount (base c) d u → Graph (GFull j).operator u 0)
    (hDiag : ∀ (j d : ℕ) (u : completedHilbert.E), HighLegs c u →
      boundedEnergy (base c) d u → finiteCount (base c) d u → Graph (GDiag j).operator u 0)
    (t : ℝ) : (C.trans (U t)) v = v ∧ (C.trans (U t)).symm v = v := by
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine rareReturn_outgoing_outer_dyadic_fixes_of_kernels (x := base c) hB Z U hU C
    (fun j => full j (tFull j)) (fun j => diag j (tDiag j)) hGraph hCOff hC t v ?_ ?_ ?_
  · intro j
    exact (hv.energyProjection (hI j)).kernel_of_finite (hSlab j)
  · intro j
    exact (rareReturn_outer_stone_fixes_kernel (hFullStone j)
      ((hv.energyProjection (hJ j)).kernel_of_finite (hFull j)) (tFull j)).1
  · intro j
    exact (rareReturn_outer_stone_fixes_kernel (hDiagStone j)
      ((hv.energyProjection (hJ j)).kernel_of_finite (hDiag j)) (tDiag j)).1

end QG.Scalar.Integration.RegisteredSplitting
