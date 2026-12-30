import QG.Approximation.Symbols.Wiring

/-! Assign derivative and tensor indices before converting them to the single list of
slots. Both reflection counts are imposed on the underlying fields. -/

noncomputable section
open Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

def backwardField (a : SourceTensor) : Bool := a == .curvature || a == .velocity

def scalarField (a : SourceTensor) : Bool := a == .velocity || a == .gradient

def fieldRank (a : SourceTensor) : ℕ :=
  match a with
  | .ricci | .curvature => 2
  | .gradient => 1
  | .velocity => 0

structure Pattern (n : ℕ) where
  field : Fin n → SourceTensor
  reversal : Even (∑ i, if backwardField (field i) then 1 else 0 : ℕ)
  reflection : Even (∑ i, if scalarField (field i) then 1 else 0 : ℕ)

variable {n : ℕ} {F : Pattern n} {E : Type}

structure Ports (F : Pattern n) (E : Type) [DecidableEq E] where
  deriv : Fin n → List E
  base : Fin n → List E
  rank : ∀ i, (base i).length = fieldRank (F.field i)
  twice : ∀ e, (∑ i, (deriv i ++ base i).count e) = 2

theorem arguments_ofFn (f : Fin n → Factor) (l : Fin n → List Axis)
    (hl : ∀ i, (l i).length = (f i).rank) :
    arguments (List.ofFn f) (List.ofFn l).flatten = List.ofFn (fun i => (f i,l i)) := by
  induction n with
  | zero => simp [arguments]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,arguments,← hl 0,
      List.take_left,List.drop_left,List.ofFn_succ (f := fun i => (f i,l i)),
      ih _ _ (fun i => hl i.succ)]

namespace Ports
variable [DecidableEq E] (p : Ports F E)

def factor (i : Fin n) : Factor := ⟨F.field i,(p.deriv i).length⟩

def indices (i : Fin n) := p.deriv i ++ p.base i

theorem length (i : Fin n) : (p.indices i).length = (p.factor i).rank := by
  rw [indices,List.length_append,p.rank,factor,Factor.rank]
  cases F.field i <;> rfl

theorem labels_length : (List.ofFn p.indices).flatten.length = slots (List.ofFn p.factor) := by
  rw [List.length_flatten,slots,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,p.length]

theorem labels_twice (e : E) : (List.ofFn p.indices).flatten.count e = 2 := by
  rw [List.count_flatten,List.map_ofFn,List.sum_ofFn]
  exact p.twice e

def ends := (endpoints p.labels_twice p.labels_length).choose

def contraction : Contraction n where
  factors := List.ofFn p.factor
  arity := List.length_ofFn
  pair := pairPermutation p.ends
  paired := mate_involutive _
  distinct := mate_ne _
  reversal := by rw [countP_ofFn]; exact F.reversal
  reflection := by rw [countP_ofFn]; exact F.reflection

theorem assignment (a : E → Axis) :
    List.ofFn (edgeValues p.ends a) =
      (List.ofFn fun i => (p.indices i).map a).flatten := by
  have he : List.ofFn (fun j => (p.ends j).1) = (List.ofFn p.indices).flatten :=
    (endpoints p.labels_twice p.labels_length).choose_spec
  unfold edgeValues
  rw [List.ofFn_comp' (fun j => (p.ends j).1) a,he,List.map_flatten,List.map_ofFn]
  rfl

theorem factors (a : E → Axis) (i : Fin n) :
    factorAt p.contraction (edgeValues p.ends a) i =
      (p.factor i,(p.indices i).map a) := by
  have h : arguments p.contraction.factors (List.ofFn (edgeValues p.ends a)) =
      List.ofFn (fun i => (p.factor i,(p.indices i).map a)) := by
    rw [p.assignment]
    exact arguments_ofFn _ _ (fun i => (List.length_map a).trans (p.length i))
  have hg : List.ofFn (factorAt p.contraction (edgeValues p.ends a)) =
      arguments p.contraction.factors (List.ofFn (edgeValues p.ends a)) := by
    let l := arguments p.contraction.factors (List.ofFn (edgeValues p.ends a))
    have hl : l.length = n := (arguments_length ..).trans p.contraction.arity
    exact (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  exact congrFun (List.ofFn_injective (hg.trans h)) i

theorem derivative_count (a : Factor) (ha : a ∈ p.contraction.factors) :
    ∃ i, a.derivatives = (p.deriv i).length := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨i,rfl⟩

end Ports
end QG.Approximation
