import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairInstalledCovariance
import QG.Scalar.Fields.Returns.Closing.RareReturnColourInstalledFlows

/-! Signed finite-strength estimates on the reached pair and the closing
single, with the original two-colour Stone groups. -/

noncomputable section

open Set Filter MeasureTheory NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private orderedRaise_apply orderedOccupation_idempotent
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedColumns

variable {H : Hilbert}

/-- The reached pair needs only the first signed graph and the energy
graphs of its exact outgoing column. The same outgoing vector belongs
to every nonnegative shifted energy graph by the two physical rows. -/
theorem rareReturn_reachedPair_firstRemainder (S : Sectors H) (c : Constants)
    (V : ℝ → Unitary H H) (G : Spectrum H) (hStone : Stone G V)
    (O T : Fin 2 → Op H) (i j : Fin 2) (a : H.E)
    {L p C C₂ t : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    (down up : ℝ → ℝ) :
    let E := (S.fock (L*c.hbar)).energy
    let v := rareReturn_orderedRaise S 1 (O i) a
    let y := rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O j) ((-Complex.I) • T j) v
    RareReturnOrderedPowerFlow E V p C →
    RareReturnOrderedPowerFlow E V (2*p) C₂ →
    Graph G.operator v y →
    RareReturnOrderedSecondRows E S O T a L i j down up →
    (∀ q ≥ 0, E.graphBound q y ((down q+up q)/L^2)) ∧
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm (V t v-v))
      (|t| * (C*((down p+up p)/L^2))) := by
  intro E v y hF hF₂ hG hRows
  have hv : rareReturn_orderedOccupation S 2 v = v := by
    dsimp only [v]
    rw [orderedRaise_apply, orderedOccupation_idempotent]
  have hLow : y = rareReturn_orderedLowAction S (O j) (T j) v := by
    dsimp only [y]
    rw [rareReturn_ordered_physicalSignedLow_eq]
  have hPrice (q : ℝ) (hq : 0 ≤ q) : E.graphBound q y ((down q+up q)/L^2) := by
    rw [hLow, rareReturn_ordered_first_pair S _ _ hv]
    exact (rareReturn_ordered_installed_shearColumn S (O j) (T j) hv (hLow ▸ hG)
      (hRows.scalarReturn q hq) (hRows.threeParticle q hq)).2
  have hE : E.nonnegative := (S.energyScale (mul_pos hL c.quantum)).nonnegative
  obtain ⟨w, hw, hn⟩ := hPrice p hp
  obtain ⟨w₂, hw₂, _⟩ := hPrice (2*p) (by positivity)
  obtain ⟨z, hz, hnz⟩ := rareReturn_ordered_stone_move hE hStone hp ht hF hF₂ hG hw hw₂
  refine ⟨hPrice, rareReturn_ordered_scaledPrice S c hL ⟨z, hz, hnz.trans ?_⟩⟩
  gcongr

/-- The physical second rows at orders `p` and `2*p` give the
quadratic remainder on the amplified closing single. The same two signed
Stone graphs and the chronological cross graph occur in both estimates. -/
theorem rareReturn_closingSingle_productRemainder (S : Sectors H) (c : Constants)
    (V : Fin 2 → ℝ → Unitary H H) (G : Fin 2 → Spectrum H)
    (hStone : ∀ i, Stone (G i) (V i)) (O T : Fin 2 → Op H)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a)
    {L p C C₂ t : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (hC : 0 ≤ C) (ht : |t| ≤ 1)
    (down up : Fin 2 → Fin 2 → ℝ → ℝ) :
    let E := (S.fock (L*c.hbar)).energy
    let v i := rareReturn_orderedRaise S 1 (O i) a
    let signed i := rareReturn_ordered_physicalSignedLow S ((-Complex.I) • O i) ((-Complex.I) • T i)
    (∀ i, RareReturnOrderedPowerFlow E (V i) p C) →
    (∀ i, RareReturnOrderedPowerFlow E (V i) (2*p) C₂) →
    (∀ i, Graph (G i).operator a ((-Complex.I) • v i)) →
    (∀ i j, i ≤ j → Graph (G j).operator (v i) (signed j (v i))) →
    (∀ i j, i ≤ j → RareReturnOrderedSecondRows E S O T a L i j (down i j) (up i j)) →
    let aL := (L : ℂ) • a
    let y i := (L : ℂ) • (-Complex.I • v i)
    let K i j := down i j p + up i j p
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm
      (V 1 t (V 0 t aL) - aL - ((t : ℂ)*Complex.I) • (y 0+y 1)))
      (((C^2*K 0 0/2+C*K 1 1/2+C*K 0 1)*t^2)/L) := by
  intro E v signed hF hF₂ hSingle hPair hRows aL y K
  have hE : E.nonnegative := (S.energyScale (mul_pos hL c.quantum)).nonnegative
  have hCol (i j : Fin 2) (hij : i ≤ j) (q : ℝ) (hq : 0 ≤ q) := by
    have hs : Graph (G i).operator a (rareReturn_orderedLowAction S (O i) (T i) a) := by
      rw [rareReturn_ordered_first_single S _ _ ha]
      exact hSingle i
    have hPair' := hPair i j hij
    dsimp only [signed] at hPair'
    rw [rareReturn_ordered_physicalSignedLow_eq] at hPair'
    exact rareReturn_ordered_installed_secondColumn S (O i) (T i) (O j) (T j)
      ha hL hs hPair' ((hRows i j hij).scalarReturn q hq) ((hRows i j hij).threeParticle q hq)
  have hp₂ : 0 ≤ 2*p := by positivity
  have h00 := hCol 0 0 le_rfl p hp
  have h11 := hCol 1 1 le_rfl p hp
  have h01 := hCol 0 1 (by decide) p hp
  have hHigh00 := (hCol 0 0 le_rfl (2*p) hp₂).2.2
  have hHigh11 := (hCol 1 1 le_rfl (2*p) hp₂).2.2
  have hHigh01 := (hCol 0 1 (by decide) (2*p) hp₂).2.2
  have hTaylor := rareReturn_ordered_installed_product_taylor hE (hStone 0) (hStone 1)
    hp hC ht (hF 0) (hF 1) (hF₂ 0) (hF₂ 1)
    h00.1 h11.1 h00.2.1 h11.2.1 h01.2.1 h00.2.2 h11.2.2 h01.2.2
    ⟨hHigh00.choose, hHigh00.choose_spec.1⟩
    ⟨hHigh11.choose, hHigh11.choose_spec.1⟩
    ⟨hHigh01.choose, hHigh01.choose_spec.1⟩
  convert rareReturn_ordered_scaledPrice S c hL hTaylor using 1
  dsimp only [K]
  ring

end QG.Scalar.Fields
