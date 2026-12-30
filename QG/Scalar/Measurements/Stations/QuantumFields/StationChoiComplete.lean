import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiChannel

/-! Complete a finite family of Choi factors by assigning its extra row to one output label. -/

noncomputable section

open QG.ScalarModel QG.Scalar.Records
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open private generatedStarAlgebra generatedStarAlgebra_coe from
  QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet

set_option autoImplicit false

/-- The extra row contributes only to the diagonal entry at `p₀`. If every
row entry belongs to the generated algebra, so does every pulled observable. -/
theorem stationChoiComplete {H : Hilbert} {r ι : Type} [Fintype r] [Fintype ι]
    (p₀ : r) (X : ι → r → Op H) (D : Op H)
    (h : (∑ l, ∑ p, (X l p).adjoint * X l p) + D.adjoint * D = 1) :
    ∃ B : Channel H (Register r), (∀ p q, B.pull (mu p q) =
      (∑ l, (X l p).adjoint * X l q) +
        if p = p₀ ∧ q = p₀ then D.adjoint * D else 0) ∧
      ∀ M : Algebra H, (∀ l p, X l p ∈ generated M) → D ∈ generated M →
        Accessible (generated M) B.pull := by
  let Y (l : Option ι) (p : r) : Op H :=
    match l with
    | none => if p = p₀ then D else 0
    | some l => X l p
  have hExtra (p q : r) : (Y none p).adjoint * Y none q =
      if p = p₀ ∧ q = p₀ then D.adjoint * D else 0 := by
    by_cases hp : p = p₀ <;> by_cases hq : q = p₀ <;> simp [Y, hp, hq]
  have hDiagonal : (∑ p, (Y none p).adjoint * Y none p) = D.adjoint * D := by
    simp only [hExtra, and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hTotal : (∑ l, ∑ p, (Y l p).adjoint * Y l p) = 1 := by
    rw [Fintype.sum_option, hDiagonal, add_comm]
    exact h
  obtain ⟨B, hB⟩ := stationChoiChannel Y hTotal
  have hEntries (p q : r) : B.pull (mu p q) =
      (∑ l, (X l p).adjoint * X l q) +
        if p = p₀ ∧ q = p₀ then D.adjoint * D else 0 := by
    rw [hB, Fintype.sum_option, hExtra, add_comm]
  refine ⟨B, hEntries, ?_⟩
  intro M hX hD A
  let S := generatedStarAlgebra M
  have hS : (S : Set (Op H)) = generated M := generatedStarAlgebra_coe M
  rw [← hS] at hX hD ⊢
  have hMu (p q : r) : B.pull (mu p q) ∈ S := by
    rw [hEntries]
    apply S.add_mem
    · exact S.sum_mem fun l _ => S.mul_mem (S.star_mem' (hX l p)) (hX l q)
    · split
      · exact S.mul_mem (S.star_mem' hD) hD
      · exact S.zero_mem
  rw [expand_mu A]
  simp only [map_sum, map_smul]
  exact S.sum_mem fun p _ => S.sum_mem fun q _ => S.smul_mem (hMu p q) _

end QG.Scalar.Measurements.Stations
