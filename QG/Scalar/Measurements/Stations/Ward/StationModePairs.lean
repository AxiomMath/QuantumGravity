import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh
import QG.ScalarModel.NullProfiles

/-! Split finite modal sums into scalar terms and complete high polar pairs. -/

noncomputable section

open QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A high angular degree together with its harmonic component. -/
abbrev StationPolarIndex := Σ l : {n : ℕ // 2 ≤ n}, Fin (2*l.val+1)

private def stationPolarMode (q : StationPolarIndex × Fin 2) : ModeIndex :=
  seedMasterHighPair q.1.1.property q.1.2 q.2

private theorem stationPolarMode_injective : Function.Injective stationPolarMode := by
  rintro ⟨⟨⟨l, hl⟩, m⟩, i⟩ ⟨⟨⟨l', hl'⟩, m'⟩, i'⟩ h
  have hDegree : l = l' := by
    have h := congrArg ModeIndex.degree h
    fin_cases i <;> fin_cases i' <;> exact h
  subst l'
  have hComponent : m = m' := by
    apply Fin.ext
    have h := congrArg (fun j : ModeIndex => j.component.val) h
    fin_cases i <;> fin_cases i' <;> exact h
  subst m'
  have hComponentIndex : i = i' := by
    have h := congrArg ModeIndex.type h
    fin_cases i <;> fin_cases i' <;> first | rfl | exact Species.noConfusion h
  subst i'
  rfl

private theorem stationPolarMode_notOrdinary (m : StationPolarIndex) (i : Fin 2) :
    ¬ ((stationPolarMode (m,i)).type = .odd ∨ (stationPolarMode (m,i)).degree < 2) := by
  refine not_or.mpr ⟨?_, ?_⟩
  · fin_cases i
    · change Species.polar ≠ Species.odd
      decide
    · change Species.scalar ≠ Species.odd
      decide
  · fin_cases i <;> exact Nat.not_lt.mpr m.1.property

private theorem stationPolarMode_exists (j : ModeIndex) (hOdd : j.type ≠ .odd)
    (hDegree : 2 ≤ j.degree) :
    ∃ i, seedMasterHighPair hDegree j.component i = j := by
  obtain ⟨kind, l, m, _⟩ := j
  cases kind with
  | scalar => exact ⟨1, rfl⟩
  | odd => exact (hOdd rfl).elim
  | polar => exact ⟨0, rfl⟩

/-- Complete each high pair meeting the original finite set. -/
theorem stationModePairs (s : Finset ModeIndex) :
    ∃ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) ∧
      (∀ j ∈ S, j ∈ s) ∧
      (∀ m ∈ P, ∃ i, seedMasterHighPair m.1.property m.2 i ∈ s) ∧
      ∀ f : ModeIndex → ℝ, Function.support f ⊆ ↑s →
        ∑ j ∈ s, f j =
          (∑ j ∈ S, f j) + ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i) := by
  classical
  let S := s.filter fun j => j.type = .odd ∨ j.degree < 2
  let H := s.filter fun j => j.type ≠ .odd ∧ 2 ≤ j.degree
  let polarIndex (j : ↥H) : StationPolarIndex :=
    ⟨⟨j.val.degree, (Finset.mem_filter.mp j.property).2.2⟩, j.val.component⟩
  let P := H.attach.image polarIndex
  refine ⟨S, P, fun _ hj => (Finset.mem_filter.mp hj).2,
    fun _ hj => (Finset.mem_filter.mp hj).1, ?_, ?_⟩
  · intro m hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    have hj := Finset.mem_filter.mp j.property
    obtain ⟨i, hi⟩ := stationPolarMode_exists j.val hj.2.1 hj.2.2
    exact ⟨i, hi.symm ▸ hj.1⟩
  · intro f hf
    let pair : StationPolarIndex × Fin 2 ↪ ModeIndex :=
      ⟨stationPolarMode, stationPolarMode_injective⟩
    let E := (P ×ˢ (Finset.univ : Finset (Fin 2))).map pair
    have hCover : s ⊆ S ∪ E := by
      intro j hj
      by_cases hOrd : j.type = .odd ∨ j.degree < 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hOrd⟩)
      · have hjH := not_or.mp hOrd
        let a : ↥H := ⟨j, Finset.mem_filter.mpr ⟨hj, hjH.1, Nat.le_of_not_gt hjH.2⟩⟩
        obtain ⟨i, hi⟩ := stationPolarMode_exists j hjH.1 (Nat.le_of_not_gt hjH.2)
        have hm : polarIndex a ∈ P := Finset.mem_image.mpr ⟨a, Finset.mem_attach H a, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨(polarIndex a,i), Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩, hi⟩)
    have hDisjoint : Disjoint S E := by
      refine Finset.disjoint_left.mpr fun j hjS hjE => ?_
      obtain ⟨⟨m,i⟩, _, rfl⟩ := Finset.mem_map.mp hjE
      exact stationPolarMode_notOrdinary m i (Finset.mem_filter.mp hjS).2
    calc
      ∑ j ∈ s, f j = ∑ j ∈ S ∪ E, f j := by
        apply Finset.sum_subset hCover
        intro j _ hj
        by_contra hNonzero
        exact hj (hf hNonzero)
      _ = _ := by
        simp only [Finset.sum_union hDisjoint, E, Finset.sum_map, Finset.sum_product,
          pair, stationPolarMode, Function.Embedding.coeFn_mk]

end QG.Scalar.Measurements.Stations
