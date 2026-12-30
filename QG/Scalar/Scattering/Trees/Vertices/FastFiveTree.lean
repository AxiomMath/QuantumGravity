import QG.Scalar.Scattering.Trees.Vertices.FastPairGauge
import QG.Scalar.Scattering.Trees.Vertices.FastDensityBound
import QG.Scalar.Scattering.Trees.Vertices.FastGaugedRicci
import QG.Scalar.Scattering.Trees.Vertices.FastPairDivision
import QG.Scalar.Scattering.Trees.Vertices.FastFiveShell

/-! `sp:II:five-uniform`. Project all metric pair fields simultaneously, before evaluating
the full density. The complementary conserved current includes the contact contribution. No
lower bound for the absolute value of an internal square enters the final constant. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel
open private jetSeed_eq_zero_of_card_ne_one from QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial

theorem exists_fastFive_tree_bound (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) (hcard : Fintype.card ι = 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ι → Four) (u : ι → Mode), FastFiveInputs δ k u →
      (∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) → ‖tree c k u‖ ≤ C := by
  obtain ⟨L,hL,hEstimate⟩ := exists_fastPairEstimate ι c hδ
  obtain ⟨M,hM,hDivision⟩ := exists_fastPairDivision ι c L hL
  have hM₀ : 0 ≤ M := le_trans (by norm_num) hM
  obtain ⟨C,hC,hBound⟩ := exists_treeDensity_bound ι c M hM₀
  refine ⟨C,hC,fun k u h hreg => ?_⟩
  have hp := hDivision δ k u h (hEstimate k u h)
  choose b hb using (fun A hA => hp A hA (hreg A hA))
  let V (A : Finset ι) := if ha : A.card = 2 then
    wardPartial c k u 1 A + (flatGauge (derivativeMultiplier k A) (b A ha), 0)
    else jetSeed u A
  have hoff (A : Finset ι) (hA : A.card ≠ 2) : V A = jetSeed u A := dite_eq_right hA
  have hV (A : Finset ι) : (∀ i j, ‖(V A).1 i j‖ ≤ M) ∧ ‖(V A).2‖ ≤ M := by
    by_cases hA : A.card = 2
    · simpa only [V, dite_eq_left hA] using hb A hA
    rw [hoff A hA]
    by_cases h₁ : A.card = 1
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h₁
      rw [show jetSeed u {a} = u a by simp [jetSeed]]
      exact ⟨fun i j => (h.metric a i j).trans hM, (h.scalar a).trans hM⟩
    rw [jetSeed_eq_zero_of_card_ne_one u A h₁]
    simp [hM₀]
  rw [five_tree_eq_gauged_density c k u hcard h.total (fun a => (h.screen a).1)
    (h.free c) hreg V hoff (fun A ha => ⟨b A ha, dite_eq_left ha⟩)]
  exact hBound k V (fun A i => (h.derivative A i).trans hM)
    (fun A => (hV A).1) (fun A => (hV A).2)

/-- The full scalar-pair to tensor-triple amplitude at unit rest mass
is bounded on the entire regular fraction region, including near
simultaneous collinearities. -/
theorem exists_fastFive_rest_bound (c : Constants) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Shell 2) (q : Shell 3), total p = (1,0) → total q = (1,0) →
      (∀ a, δ ≤ ‖q a‖) →
      (∀ B : Finset (PairIndex 2 3), B.card = 2 → squareMass (signedLegs p q) B ≠ 0) →
      ∀ (i : Spins 2) (j : Spins 3), (∀ a, i a = sc) → (∀ a, j a ≠ sc) →
        ‖treeEntry c p q i j‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_fastFive_tree_bound (PairIndex 2 3) c (by simp [PairIndex]) hδ
  exact ⟨C,hC,fun p q hp hq he hreg i j hi hj =>
    h _ _ (fastFiveInputs_rest hδ hd p q hp hq he i j hi hj) hreg⟩

end QG.Scalar.Scattering
