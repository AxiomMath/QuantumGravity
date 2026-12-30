import QG.Scalar.Integration.Splitting.RegisteredColourCompression
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Support and reduction for the original interval-compressed
colour generators and their Stone groups. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private stoneOrbit_continuous from QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : Set ℝ} {G : Spectrum completedHilbert}
variable {first : ℕ} {stage : ℕ → ℕ} {common subtracted : ℕ → Finset ℕ}
variable {B price : ℕ → ℝ} {K : ℕ → ℕ → Op completedHilbert}
variable {near middle T : ℕ → Op completedHilbert} {χ χwide : ℕ → ℝ → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- The complementary energy support is preserved by the joint cutoff.
The literal finite readbacks then give a zero column on the entire
complement by closedness. -/
theorem ColourCompressionReadback.kernel_off
    (hRead : ColourCompressionReadback c G A first stage common subtracted B price K near middle T χ χwide)
    (hA : MeasurableSet A) {v : completedHilbert.E} (hv : (base c).F.energy.P A v = 0) :
    Graph G.operator v 0 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let u (d : ℕ) : completedHilbert.E := (compressionInput (base c) d d v).val
  apply rareReturn_outer_generator_zero_of_limits (G := G) (vCut := u) (gCut := fun _ => 0)
    (collisionCore_project_tendsto (base c) v)
  · refine Eventually.of_forall fun d => ?_
    let N : Op completedHilbert := (base c).F.number.P (Iic (d : ℝ))
    have hc : E.P A (u d) = 0 := by
      change (E.P A * E.P (Iic (d : ℝ))) (N v) = 0
      rw [← E.inter _ _ hA measurableSet_Iic, inter_comm, E.inter _ _ measurableSet_Iic hA]
      change E.P (Iic (d : ℝ)) ((E.P A * N) v) = 0
      rw [(energy_number_commute (base c) hA (measurableSet_Iic (a := (d : ℝ)))).eq]
      change E.P (Iic (d : ℝ)) (N (E.P A v)) = 0
      rw [show E.P A v = 0 from hv, N.map_zero, (E.P (Iic (d : ℝ))).map_zero]
    let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage
    let P (j : ℕ) := outerSubtractionProjection completedSectors c first (B j) (price j)
    let R (j : ℕ) (w : completedHilbert.E) :=
      P j (near j (middle j (T j (middle j (near j (P j w))))))
    have hR (j : ℕ) : R j 0 = 0 := by simp only [R, map_zero]
    have hRead' := hRead d d (u d) (compressionInput_energy (x := base c) d d v)
      (compressionInput_count (x := base c) d d v)
    change Graph G.operator (u d) (E.P A
      ((∑ j ∈ common d, D j (K d j (D j (E.P A (u d))))) +
        ∑ j ∈ subtracted d, (1/2 : ℂ) •
          (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) (E.P A (u d)))) +
            E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) (E.P A (u d))))))) at hRead'
    rw [hc] at hRead'
    simpa only [map_zero, hR, add_zero, smul_zero, Finset.sum_const_zero] using hRead'
  · exact Eventually.of_forall fun _ => rfl

/-- The group fixes the complement of the compression, and unitarity
makes the complementary and interval subspaces reducing. -/
theorem colourStone_support_of_kernel
    (hA : MeasurableSet A) {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U)
    (hKernel : ∀ v : completedHilbert.E, (base c).F.energy.P A v = 0 → Graph G.operator v 0) :
    (∀ t (v : completedHilbert.E), (base c).F.energy.P A v = 0 → U t v = v) ∧
    (∀ t (v : completedHilbert.E),
      (base c).F.energy.P A (U t v) = U t ((base c).F.energy.P A v)) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P := E.P A
  let Q := E.P Aᶜ
  have hFix (t : ℝ) (v : completedHilbert.E) (hv : P v = 0) : U t v = v :=
    (rareReturn_outer_stone_fixes_kernel hU (hKernel v hv) t).1
  refine ⟨hFix, ?_⟩
  intro t v
  have hComp (w : completedHilbert.E) : P w + Q w = w := outer_projection_compl E hA w
  have hOff (w : completedHilbert.E) : U t (Q w) = Q w := by
    apply hFix
    change (E.P A * E.P Aᶜ) w = 0
    rw [← E.inter _ _ hA hA.compl, inter_compl_self]
    exact (lawZero E MeasurableSet.empty w).mp measure_empty
  have hQ (z w : completedHilbert.E) : ⟪z, Q w⟫_ℂ = ⟪Q z, w⟫_ℂ := by
    rw [← Q.adjoint_inner_right, (E.symm _ hA.compl).adjoint_eq]
  have hQu : Q (U t v) = Q v := by
    apply ext_inner_left ℂ
    intro z
    calc
      ⟪z, Q (U t v)⟫_ℂ = ⟪Q z, U t v⟫_ℂ := hQ z (U t v)
      _ = ⟪U t (Q z), U t v⟫_ℂ := by rw [hOff]
      _ = ⟪Q z, v⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
      _ = ⟪z, Q v⟫_ℂ := (hQ z v).symm
  change P (U t v) = U t (P v)
  calc
    P (U t v) = U t v - Q (U t v) := eq_sub_of_add_eq (hComp (U t v))
    _ = U t v - Q v := by rw [hQu]
    _ = U t (v - Q v) := by rw [map_sub, hOff]
    _ = U t (P v) := congrArg (U t) (eq_sub_of_add_eq (hComp v)).symm

theorem ColourCompressionReadback.stone_support
    (hRead : ColourCompressionReadback c G A first stage common subtracted B price K near middle T χ χwide)
    (hA : MeasurableSet A) {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U) :
    (∀ t (v : completedHilbert.E), (base c).F.energy.P A v = 0 → U t v = v) ∧
    (∀ t (v : completedHilbert.E),
      (base c).F.energy.P A (U t v) = U t ((base c).F.energy.P A v)) :=
  colourStone_support_of_kernel hA hU (fun _ hv => hRead.kernel_off hA hv)

/-- Both interval kernels apply off the larger window. Its diagonal
graph reads the sum on the same vector. -/
theorem colour_kernel_off_of_sum {A₀ A₁ : Set ℝ} {G₀ G₁ : Spectrum completedHilbert}
    (hA : MeasurableSet A) (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁)
    (hSub₀ : A₀ ⊆ A) (hSub₁ : A₁ ⊆ A)
    (h₀ : ∀ v : completedHilbert.E, (base c).F.energy.P A₀ v = 0 → Graph G₀.operator v 0)
    (h₁ : ∀ v : completedHilbert.E, (base c).F.energy.P A₁ v = 0 → Graph G₁.operator v 0)
    (hSum : ∀ v w₀ w₁ : completedHilbert.E, Graph G₀.operator v w₀ → Graph G₁.operator v w₁ →
      Graph G.operator v (w₀ + w₁)) {v : completedHilbert.E} (hv : (base c).F.energy.P A v = 0) :
    Graph G.operator v 0 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hOff (I : Set ℝ) (hI : MeasurableSet I) (hSub : I ⊆ A) : E.P I v = 0 := by
    calc
      E.P I v = E.P A (E.P I v) := (outer_projection_of_subset E hI hA hSub v).symm
      _ = E.P I (E.P A v) := by
        change (E.P A * E.P I) v = (E.P I * E.P A) v
        rw [← E.inter _ _ hA hI, ← E.inter _ _ hI hA, inter_comm]
      _ = 0 := by rw [show E.P A v = 0 from hv, (E.P I).map_zero]
  simpa only [zero_add] using hSum v 0 0 (h₀ v (hOff A₀ hA₀ hSub₀)) (h₁ v (hOff A₁ hA₁ hSub₁))

/-- The addition and strong continuity inputs for a family of
closed Stone groups on an installed partition. -/
theorem colourStone_group_laws {H : Hilbert} {Z : ℕ → Spectrum H}
    {W : ℕ → ℝ → Unitary H H} (hStone : ∀ j, Stone (Z j) (W j)) :
    (∀ j s t v, W j s (W j t v) = W j (s + t) v) ∧
    (∀ j (v : H.E), Continuous (fun t => W j t v)) :=
  ⟨fun j => stone_add (hStone j), fun j => stoneOrbit_continuous (hStone j)⟩

end QG.Scalar.Integration.RegisteredSplitting
