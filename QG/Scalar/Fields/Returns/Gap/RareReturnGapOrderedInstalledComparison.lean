import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! Apply the signed Stone comparison to precisely the five low-occupation
columns, on the laboratory graph and after inverse dilation. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- The resolved row data for the three possible chronological second
columns. Both graph orders use the same occupation vectors. -/
structure RareReturnOrderedSecondRows (E : Spectrum H) (S : Sectors H)
    (oneTwo twoThree : Fin 2 → Op H) (a : H.E) (L : ℝ)
    (first second : Fin 2) (Kreturn Krise : ℝ → ℝ) : Prop where
  scalarReturn : ∀ q ≥ 0, E.graphBound q
    ((rareReturn_orderedRaise S 1 (oneTwo second)).adjoint
      (rareReturn_orderedRaise S 1 (oneTwo first) a)) (Kreturn q/L^2)
  threeParticle : ∀ q ≥ 0, E.graphBound q
    (rareReturn_orderedRaise S 2 (twoThree second)
      (rareReturn_orderedRaise S 1 (oneTwo first) a)) (Krise q/L^2)

/-- The resolved row data for a first column on the shear pair. -/
structure RareReturnOrderedShearRows (E : Spectrum H) (S : Sectors H)
    (oneTwo twoThree : Fin 2 → Op H) (b : H.E) (L : ℝ)
    (colour : Fin 2) (Kreturn Krise : ℝ → ℝ) : Prop where
  scalarReturn : ∀ q ≥ 0, E.graphBound q
    ((rareReturn_orderedRaise S 1 (oneTwo colour)).adjoint b) (Kreturn q/L)
  threeParticle : ∀ q ≥ 0, E.graphBound q
    (rareReturn_orderedRaise S 2 (twoThree colour) b) (Krise q/L)

/-- The amplified laboratory single and laboratory shear pair undergo the
same chronological product. The comparison is measured in the comoving
graph. Installation requires only the two single, three intermediate pair,
and two shear-pair inputs that occur in this proof. -/
theorem rareReturn_ordered_installed_comparison (S : Sectors H) (c : Constants)
    (G : Fin 2 → Spectrum H) (U : Fin 2 → ℝ → Unitary H H)
    (hStone : ∀ i, Stone (G i) (U i))
    (oneTwo twoThree : Fin 2 → Op H) {a b : H.E}
    (ha : rareReturn_orderedOccupation S 1 a = a)
    (hb : rareReturn_orderedOccupation S 2 b = b)
    {L p C C₂ t : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    {down up : Fin 2 → Fin 2 → ℝ → ℝ} {shearDown shearUp : Fin 2 → ℝ → ℝ} :
    let E := (S.fock (L*c.hbar)).energy
    (∀ i, RareReturnOrderedPowerFlow E (U i) p C) →
    (∀ i, RareReturnOrderedPowerFlow E (U i) (2*p) C₂) →
    (∀ i, Graph (G i).operator a (rareReturn_orderedLowAction S (oneTwo i) (twoThree i) a)) →
    (∀ i j, i ≤ j → Graph (G j).operator (rareReturn_orderedRaise S 1 (oneTwo i) a)
      (rareReturn_orderedLowAction S (oneTwo j) (twoThree j)
        (rareReturn_orderedRaise S 1 (oneTwo i) a))) →
    (∀ i, Graph (G i).operator b (rareReturn_orderedLowAction S (oneTwo i) (twoThree i) b)) →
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
  intro E hFlow hFlow₂ hSingle hPair hShear hSecond hFirst aL leading K KS Ecom
  have hE : E.nonnegative := (freeOrbit (S.fock (L*c.hbar)) (mul_pos hL c.quantum)).positive
  have hp₂ : 0 ≤ 2*p := by positivity
  have hcol (i j : Fin 2) (hij : i ≤ j) (q : ℝ) (hq : 0 ≤ q) :=
    rareReturn_ordered_installed_secondColumn S (oneTwo i) (twoThree i) (oneTwo j) (twoThree j)
      ha hL (hSingle i) (hPair i j hij) ((hSecond i j hij).scalarReturn q hq)
      ((hSecond i j hij).threeParticle q hq)
  have hscol (i : Fin 2) (q : ℝ) (hq : 0 ≤ q) :=
    rareReturn_ordered_installed_shearColumn S (oneTwo i) (twoThree i)
      hb (hShear i) ((hFirst i).scalarReturn q hq) ((hFirst i).threeParticle q hq)
  have h00 := hcol 0 0 le_rfl p hp
  have h11 := hcol 1 1 le_rfl p hp
  have h10 := hcol 0 1 (by decide) p hp
  have hHigh00 := (hcol 0 0 le_rfl (2*p) hp₂).2.2
  have hHigh11 := (hcol 1 1 le_rfl (2*p) hp₂).2.2
  have hHigh10 := (hcol 0 1 (by decide) (2*p) hp₂).2.2
  have hs0 := hscol 0 p hp
  have hs1 := hscol 1 p hp
  have hsHigh0 := (hscol 0 (2*p) hp₂).2
  have hsHigh1 := (hscol 1 (2*p) hp₂).2
  have hTaylor := rareReturn_ordered_installed_product_taylor hE (hStone 0) (hStone 1)
    hp hC ht (hFlow 0) (hFlow 1) (hFlow₂ 0) (hFlow₂ 1)
    h00.1 h11.1 h00.2.1 h11.2.1 h10.2.1 h00.2.2 h11.2.2 h10.2.2
    (let ⟨w, hw, _⟩ := hHigh00; ⟨w, hw⟩)
    (let ⟨w, hw, _⟩ := hHigh11; ⟨w, hw⟩)
    (let ⟨w, hw, _⟩ := hHigh10; ⟨w, hw⟩)
  have hMove := rareReturn_ordered_installed_product_move hE (hStone 0) (hStone 1)
    hp hC ht (hFlow 0) (hFlow 1) (hFlow₂ 0) (hFlow₂ 1)
    hs0.1 hs1.1 hs0.2 hs1.2
    (let ⟨w, hw, _⟩ := hsHigh0; ⟨w, hw⟩)
    (let ⟨w, hw, _⟩ := hsHigh1; ⟨w, hw⟩)
  constructor
  · convert rareReturn_ordered_scaledPrice S c hL hTaylor using 1
    dsimp only [K]
    ring
  · convert rareReturn_ordered_scaledPrice S c hL hMove using 1
    dsimp only [KS]
    ring

end QG.Scalar.Fields
