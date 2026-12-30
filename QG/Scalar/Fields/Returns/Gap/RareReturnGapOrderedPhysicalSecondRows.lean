import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedPrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorDaughterPrefix

/-! The exact physical second columns, including both possible
descendant choices of the initially opened pair. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarDescendantFactor from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorScalarVertexConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private orderedRaise_apply from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

def rareReturn_ordered_physicalTwoThree (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (B : Finset ℕ) : Op H :=
  rareReturn_ordered_physicalMixedDaughterPrefix S c cut D B +
    rareReturn_ordered_physicalTensorDaughterPrefix S c cut D B

/-- Supply every exact wave premise of the installed second-row
estimate using the bounded physical colour prefixes. The bounds are
simultaneous in the input scale, shell lists, and nonnegative graph order. -/
theorem rareReturn_ordered_physicalSecondRows (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ Creturn Cmix A₀ A₁ C₁ : ℝ,
      0 ≤ Creturn ∧ 0 ≤ Cmix ∧ 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ C₁ ∧
      ∀ {H : Hilbert} (S : Sectors H) (A : Fin 2 → Finset ℕ)
        (i j : Fin 2) {L R W : ℝ}, 0 < L → 0 < R → 0 ≤ W →
        (∀ n ∈ A i ∪ A j, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        ∀ {u : H.E}, rareReturn_orderedOccupation S 1 u = u →
        (S.wave 1 u =ᵐ[volume] fun k s => if s = (fun _ => sc) then f (k 0) else 0) →
        let oneTwo j := rareReturn_ordered_physicalOpening S c cut D (A j)
        let twoThree j := rareReturn_ordered_physicalTwoThree S c cut D (A j)
        let Rad := 4*R*W*(1+8*W)
        let N := ((A i).card*(A j).card : ℝ)
        let Kreturn q := (1+c.hbar*R)^q * (N*Creturn*W^8*R^2) * ‖f‖
        let Kmix q := (1+c.hbar*Rad)^q * Real.sqrt (Fintype.card (Spins 3)) *
          (N * 81 * ‖tensorScalarDescendantFactor‖ * Real.sqrt (Cmix*R^4*W^16) * ‖f‖)
        let Ktensor q := N * (‖tensorScalarDescendantFactor‖ * 9 * (1+c.hbar*Rad)^q *
          (Real.sqrt (A₀*tensorScalarVertexConstant c^2*R^4*W^14) +
            Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (A₁*C₁^2*R^4*W^14)) * ‖f‖)
        RareReturnOrderedSecondRows (S.fock (L*c.hbar)).energy S
          oneTwo twoThree u L i j Kreturn (fun q => Kmix q+Ktensor q) := by
  obtain ⟨Cr,Cm,A₀,A₁,C₁,hCr,hCm,hA₀,hA₁,hC₁,hprice⟩ := rareReturn_ordered_secondRows_of_waves c cut D
  refine ⟨Cr,Cm,A₀,A₁,C₁,hCr,hCm,hA₀,hA₁,hC₁,?_⟩
  intro H S A i j L R W hL hR hW hwidth f hf u hu huWave oneTwo twoThree Rad N Kreturn Kmix Ktensor
  let pair := rareReturn_orderedRaise S 1 (oneTwo i) u
  let mix := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalMixedDaughterPrefix S c cut D (A j)) pair
  let ten := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTensorDaughterPrefix S c cut D (A j)) pair
  have hCoord := rareReturn_ordered_physicalSingleCoord_of_wave S u f huWave
  obtain ⟨hDown,hDown₀⟩ := rareReturn_ordered_physicalReturn_wave S c cut D (A i) (A j) hu f hCoord
  obtain ⟨hMix,hMix₀⟩ := rareReturn_ordered_physicalMixedDaughterPrefix_wave S c cut D (A i) (A j) hu f hCoord
  obtain ⟨hTen,hTen₀⟩ := rareReturn_ordered_physicalTensorDaughterPrefix_wave S c cut D (A i) (A j) hu f hCoord
  have hEq : rareReturn_orderedRaise S 2 (twoThree j) pair = mix + ten := by
    simp only [twoThree, rareReturn_ordered_physicalTwoThree, mix, ten, orderedRaise_apply,
      add_apply, map_add]
  exact hprice S oneTwo twoThree i j (A i) (A j) hL hR hW hwidth f hf
    hDown hDown₀ ⟨mix,ten,hEq,hMix,hTen,hMix₀,hTen₀⟩

end QG.Scalar.Fields
