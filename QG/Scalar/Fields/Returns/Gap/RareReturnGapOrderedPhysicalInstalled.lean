import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearPrices
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalUpAverages

/-! Installation interface for the signed two-stage averaged shell
generators and the chronological unitary comparison. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- Apply the chronological comparison to the physical shell prefixes.
The graph installation is required only for the original scalar input,
its three reachable ordered pair columns, and the physical shear input. -/
theorem rareReturn_ordered_physicalInstalled_comparison (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (A : Fin 2 → Finset ℕ)
    (G : Fin 2 → Spectrum H) (U : Fin 2 → ℝ → Unitary H H)
    (hStone : ∀ i, Stone (G i) (U i))
    (signedOneTwo signedTwoThree : Fin 2 → Op H)
    (hOpening : ∀ i, signedOneTwo i = (-Complex.I) • rareReturn_ordered_physicalOpening S c cut D (A i))
    (hRise : ∀ i, signedTwoThree i = (-Complex.I) • rareReturn_ordered_physicalTwoThree S c cut D (A i))
    {a b : H.E} (ha : rareReturn_orderedOccupation S 1 a = a)
    (hb : rareReturn_orderedOccupation S 2 b = b)
    {L p C C₂ t : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    {down up : Fin 2 → Fin 2 → ℝ → ℝ} {shearDown shearUp : Fin 2 → ℝ → ℝ} :
    let E := (S.fock (L*c.hbar)).energy
    let oneTwo i := rareReturn_ordered_physicalOpening S c cut D (A i)
    let twoThree i := rareReturn_ordered_physicalTwoThree S c cut D (A i)
    let signed i := rareReturn_ordered_physicalSignedLow S (signedOneTwo i) (signedTwoThree i)
    (∀ i, RareReturnOrderedPowerFlow E (U i) p C) →
    (∀ i, RareReturnOrderedPowerFlow E (U i) (2*p) C₂) →
    (∀ i, Graph (G i).operator a (signed i a)) →
    (∀ i j, i ≤ j → Graph (G j).operator (rareReturn_orderedRaise S 1 (oneTwo i) a)
      (signed j (rareReturn_orderedRaise S 1 (oneTwo i) a))) →
    (∀ i, Graph (G i).operator b (signed i b)) →
    (∀ i j, i ≤ j → RareReturnOrderedSecondRows E S oneTwo twoThree a L i j (down i j) (up i j)) →
    (∀ i, RareReturnOrderedShearRows E S oneTwo twoThree b L i (shearDown i) (shearUp i)) →
    let aL := (L : ℂ) • a
    let leading (i : Fin 2) := (L : ℂ) • (-Complex.I • rareReturn_orderedRaise S 1 (oneTwo i) a)
    let K (i j : Fin 2) := down i j p + up i j p
    let KS (i : Fin 2) := shearDown i p + shearUp i p
    let Ecom := (S.fock c.hbar).energy
    Ecom.graphBound p ((S.scaling L).symm
      (U 1 t (U 0 t aL) - aL - ((t : ℂ)*Complex.I) • (leading 0 + leading 1)))
      (((C^2*K 0 0/2 + C*K 1 1/2 + C*K 0 1)*t^2)/L) ∧
    Ecom.graphBound p ((S.scaling L).symm (U 1 t (U 0 t b) - b))
      (((C^2*KS 0+C*KS 1)*|t|)/L) := by
  intro E oneTwo twoThree signed hFlow hFlow₂ hSingle hPair hShear hSecond hFirst aL leading K KS Ecom
  have hSigned (i : Fin 2) : signed i = rareReturn_orderedLowAction S (oneTwo i) (twoThree i) := by
    dsimp only [signed, oneTwo, twoThree]
    rw [hOpening, hRise, rareReturn_ordered_physicalSignedLow_eq]
  exact rareReturn_ordered_installed_comparison S c G U hStone oneTwo twoThree ha hb hL hp hC ht
    hFlow hFlow₂
    (fun i => by simpa only [hSigned] using hSingle i)
    (fun i j hij => by simpa only [hSigned] using hPair i j hij)
    (fun i => by simpa only [hSigned] using hShear i)
    hSecond hFirst

end QG.Scalar.Fields
