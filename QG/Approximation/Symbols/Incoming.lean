import QG.Approximation.Symbols.Ports

/-! Route a finite list of contracted derivatives to its specified factor. Counts and products commute with gathering all incoming lists. -/

noncomputable section
open Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n : ℕ} {E : Type}

def deliver (j i : Fin n) (l : List E) := if i = j then l else []

theorem count_deliver [DecidableEq E] (j : Fin n) (l : List E) (e : E) :
    ∑ i, (deliver j i l).count e = l.count e := by
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [deliver]
  exact fun i _ hi => by simp [deliver,hi]

theorem prod_deliver (j : Fin n) (l : List E) (g : Fin n → E → ℂ) :
    ∏ i, ((deliver j i l).map (g i)).prod = (l.map (g j)).prod := by
  rw [prod_eq_single_of_mem j (mem_univ _)]
  · simp [deliver]
  exact fun i _ hi => by simp [deliver,hi]

def incoming (s : Fin n → Fin n) (l : Fin n → List E) (j : Fin n) :=
  (List.ofFn (fun i => deliver (s i) j (l i))).flatten

theorem count_incoming [DecidableEq E] (s : Fin n → Fin n) (l : Fin n → List E) (e : E) :
    ∑ j, (incoming s l j).count e = ∑ i, (l i).count e := by
  simp only [incoming,List.count_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => count_deliver _ _ _

theorem prod_incoming (s : Fin n → Fin n) (l : Fin n → List E) (g : Fin n → E → ℂ) :
    ∏ j, ((incoming s l j).map (g j)).prod = ∏ i, ((l i).map (g (s i))).prod := by
  simp only [incoming,List.map_flatten,List.prod_flatten,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply]
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_deliver _ _ _

end QG.Approximation
