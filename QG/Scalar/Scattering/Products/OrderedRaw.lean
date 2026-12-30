import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Products.OrderedDivision

/-! Ordered mark products and their vacuum division on finite occupations. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- Bounded representatives of the partial mark operators give raw ordered
products and vacuum-divided coefficients within the same occupation bounds. -/
theorem exists_orderedRaw {H : Hilbert} (S : Sectors H) (J : Unitary H H)
    {n : ℕ} (K : Fin n → PartialOp H) (X : Fin n → Op H)
    (h : ∀ i (k : ℕ), k < n → ∀ v ∈ orderedLow S (2*k),
      X i v ∈ orderedLow S (2*k+2) ∧ Graph (K i) (J v) (J (X i v))) :
    ∃ a b : Finset (Fin n) → H.E,
      a ∅ = S.vac ∧
      (∀ A i, (∀ j ∈ A, i < j) → a (insert i A) = X i (a A)) ∧
      (∀ A, a A ∈ orderedLow S (2*A.card)) ∧
      (∀ A, QG.Targets.Evaluates ((A.sort (· ≤ ·)).map K) (J S.vac) (J (a A))) ∧
      (∀ A, ∑ B ∈ A.powerset, ⟪S.vac,a B⟫_ℂ • b (A \ B) = a A) ∧
      ∀ A, b A ∈ orderedLow S (2*A.card) := by
  let run (l : List (Fin n)) : H.E := l.foldr (fun i v => X i v) S.vac
  have hRun (l : List (Fin n)) (hl : l.length ≤ n) :
      run l ∈ orderedLow S (2*l.length) ∧
      QG.Targets.Evaluates (l.map K) (J S.vac) (J (run l)) := by
    induction l with
    | nil => exact ⟨orderedLow_vac S, rfl⟩
    | cons i rest ih =>
      have hk : rest.length < n := Nat.lt_of_succ_le hl
      obtain ⟨hLow, hEval⟩ := ih hk.le
      obtain ⟨hMem, hDom, hVal⟩ := h i rest.length hk (run rest) hLow
      refine ⟨?_, ?_⟩
      · simpa only [run, List.foldr_cons, List.length_cons, Nat.mul_succ] using hMem
      · exact ⟨⟨J (run rest), hDom⟩, hEval, hVal⟩
  let a (A : Finset (Fin n)) : H.E := run (A.sort (· ≤ ·))
  have ha : a ∅ = S.vac := by simp [a, run]
  have hInsert (A : Finset (Fin n)) (i : Fin n) (hi : ∀ j ∈ A, i < j) :
      a (insert i A) = X i (a A) := by
    have hin : i ∉ A := fun hm => (lt_irrefl i) (hi i hm)
    simp only [a, Finset.sort_insert (· ≤ ·) (fun j hj => (hi j hj).le) hin,
      run, List.foldr_cons]
  have hProduct (A : Finset (Fin n)) :
      a A ∈ orderedLow S (2*A.card) ∧
      QG.Targets.Evaluates ((A.sort (· ≤ ·)).map K) (J S.vac) (J (a A)) := by
    have hl : (A.sort (· ≤ ·)).length ≤ n := by simpa using Finset.card_le_univ A
    simpa only [a, Finset.length_sort] using hRun (A.sort (· ≤ ·)) hl
  obtain ⟨b, hb, _⟩ := orderedDivision S.vac S.vac_unit a ha
  refine ⟨a, b, ha, hInsert, fun A => (hProduct A).1, fun A => (hProduct A).2, hb, ?_⟩
  intro A
  apply orderedDivision_mem_submodule S.vac_unit ha hb (orderedLow S (2*A.card)) A
  intro B hBA
  exact orderedLow_mono S (Nat.mul_le_mul_left 2 (Finset.card_le_card hBA)) (hProduct B).1

end QG.Scalar.Scattering
