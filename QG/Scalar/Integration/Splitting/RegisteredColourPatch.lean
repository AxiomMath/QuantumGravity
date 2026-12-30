import QG.Scalar.Integration.Splitting.RegisteredColourPartition
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDyadicSlabs

/-! Clipped number bounds for the installed slab and boundary composition. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering Fields
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- The same clipped number bound holds for the map and its inverse at
every upper clipping level. -/
def ColourClipBound (c : Constants) (r : ℕ) (K : ℝ)
    (V : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ (L : ℕ) (v : completedHilbert.E),
    let W := radialClip (radialNumber (base c)) 0 L r
    ‖W (V v)‖ ≤ K * ‖W v‖ ∧ ‖W (V.symm v)‖ ≤ K * ‖W v‖

private theorem colourClip_trans {c : Constants} {r : ℕ} {K M : ℝ}
    {V Q : Unitary completedHilbert completedHilbert} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hV : ColourClipBound c r K V) (hQ : ColourClipBound c r M Q) :
    ColourClipBound c r (K * M) (V.trans Q) := by
  intro L v
  let W : Op completedHilbert := radialClip (radialNumber (base c)) 0 L r
  change ‖W (Q (V v))‖ ≤ (K * M) * ‖W v‖ ∧ ‖W (V.symm (Q.symm v))‖ ≤ (K * M) * ‖W v‖
  constructor
  · calc
      _ ≤ M * ‖W (V v)‖ := (hQ L (V v)).1
      _ ≤ M * (K * ‖W v‖) := mul_le_mul_of_nonneg_left (hV L v).1 hM
      _ = _ := by ring
  · calc
      _ ≤ K * ‖W (Q.symm v)‖ := (hV L (Q.symm v)).2
      _ ≤ K * (M * ‖W v‖) := mul_le_mul_of_nonneg_left (hQ L v).2 hK
      _ = _ := (mul_assoc _ _ _).symm

/-- The boundary applies the full evolution followed by the left and right
actions. The slab acts after this boundary composition. The same bound
(K^4) applies in reverse order to the inverse. -/
theorem outerDyadic_colourClip (c : Constants) {B : ℝ} (hB : 0 < B)
    (U C : Unitary completedHilbert completedHilbert)
    (slab full left right : ℕ → Unitary completedHilbert completedHilbert)
    (hReduceI : ∀ j (v : completedHilbert.E),
      (base c).F.energy.P (rareReturn_outerDyadicSlab B j) (slab j v) =
        slab j ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hReduceJ : ∀ j (v : completedHilbert.E),
      (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) (right j (left j (full j v))) =
        right j (left j (full j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))))
    (hSlab : ∀ j (v : completedHilbert.E),
      U ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v) =
        slab j ((base c).F.energy.P (rareReturn_outerDyadicSlab B j) v))
    (hOff : ∀ v : completedHilbert.E,
      C ((base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v) =
        (base c).F.energy.P (⋃ j, rareReturn_outerDyadicBoundaryWindow B j)ᶜ v)
    (hOn : ∀ j (v : completedHilbert.E),
      C ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v) =
        right j (left j (full j ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v))))
    (r : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hSlabClip : ∀ j, ColourClipBound c r K (slab j))
    (hFullClip : ∀ j, ColourClipBound c r K (full j))
    (hLeftClip : ∀ j, ColourClipBound c r K (left j))
    (hRightClip : ∀ j, ColourClipBound c r K (right j)) :
    ∃ K' ≥ (1 : ℝ), ColourClipBound c r K' (C.trans U) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let boundary (j : ℕ) := ((full j).trans (left j)).trans (right j)
  obtain ⟨hI, hIApart, hCover, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hJApart, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hSlabOff (v : completedHilbert.E) : U (E.P (⋃ j, I j)ᶜ v) = E.P (⋃ j, I j)ᶜ v := by
    have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
    change U (E.P (⋃ j, rareReturn_outerDyadicSlab B j)ᶜ v) =
      E.P (⋃ j, rareReturn_outerDyadicSlab B j)ᶜ v
    rw [hCover, compl_univ, hEmpty, map_zero]
  have hU : ColourClipBound c r K U :=
    radialClip_partition_bound c I hI hIApart U slab hReduceI hSlab hSlabOff hK r hSlabClip
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hK₂ : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le hK hK
  have hK₃ : 1 ≤ K * K * K := one_le_mul_of_one_le_of_one_le hK₂ hK
  have hBoundaryClip (j : ℕ) : ColourClipBound c r (K * K * K) (boundary j) :=
    colourClip_trans (zero_le_one.trans hK₂) hK₀
      (colourClip_trans hK₀ hK₀ (hFullClip j) (hLeftClip j)) (hRightClip j)
  have hC : ColourClipBound c r (K * K * K) C :=
    radialClip_partition_bound c J hJ hJApart C boundary hReduceJ hOn hOff hK₃ r hBoundaryClip
  refine ⟨K ^ 4, one_le_pow₀ hK, ?_⟩
  rw [show K ^ 4 = K * K * K * K by ring]
  exact colourClip_trans (zero_le_one.trans hK₃) hK₀ hC hU

end QG.Scalar.Integration.RegisteredSplitting
