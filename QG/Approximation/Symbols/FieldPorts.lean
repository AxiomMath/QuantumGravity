import QG.Approximation.Symbols.Gram

/-! Use two derivatives on a second slot to test each tensor. Take four derivatives on a scalar including the derivative of the gradient when present. Every edge then has exactly two endpoints. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {n : ℕ} {E : Type}

def terminal (a : SourceTensor) (i j : E) : List E :=
  match a with
  | .ricci | .curvature => [i,j]
  | .gradient => [j]
  | .velocity => []

def localDeriv (a : SourceTensor) (i j : E) : List E :=
  match a with
  | .ricci | .curvature => []
  | .gradient => [i,i,j]
  | .velocity => [i,i,j,j]

def routed (a : SourceTensor) (i j : E) : List E :=
  match a with
  | .ricci | .curvature => [i,j]
  | .gradient | .velocity => []

theorem terminal_rank (a : SourceTensor) (i j : E) :
    (terminal a i j).length = fieldRank a := by cases a <;> rfl

theorem local_count [DecidableEq E] (a : SourceTensor) (i j e : E) :
    (routed a i j).count e + (localDeriv a i j).count e + (terminal a i j).count e =
      2 * (if i = e then 1 else 0) + 2 * (if j = e then 1 else 0) := by
  cases a <;> simp only [terminal,localDeriv,routed,List.count_cons,List.count_nil,
    beq_iff_eq] <;> split_ifs <;> decide

theorem ports_count [DecidableEq E] (F : Pattern n) (t : Fin n → Fin n)
    (e : Fin n × Bool ≃ E) (x : E) :
    let l := fun i => routed (F.field i) (e (i,false)) (e (i,true))
    (∑ i, (incoming t l i ++ localDeriv (F.field i) (e (i,false)) (e (i,true)) ++
      terminal (F.field i) (e (i,false)) (e (i,true))).count x) = 2 := by
  dsimp only
  simp only [List.count_append,sum_add_distrib,count_incoming]
  rw [← sum_add_distrib,← sum_add_distrib]
  simp_rw [local_count]
  obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective x
  cases b <;> simp [e.injective.eq_iff,Prod.mk.injEq]

namespace Pattern
variable (F : Pattern n) (t : Fin n → Fin n)

def ports : Ports F (Fin n × Bool) where
  deriv i := incoming t (fun j => routed (F.field j) (j,false) (j,true)) i ++
    localDeriv (F.field i) (i,false) (i,true)
  base i := terminal (F.field i) (i,false) (i,true)
  rank _ := terminal_rank _ _ _
  twice := ports_count F t (Equiv.refl _)

end Pattern

theorem edge_sum (g : Fin n → Axis → Axis → ℂ) :
    ∑ a : Fin n × Bool → Axis, ∏ i, g i (a (i,false)) (a (i,true)) =
      ∏ i, ∑ r, ∑ s, g i r s := by
  let e : (Fin n × Bool → Axis) ≃ (Fin n → Axis × Axis) :=
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd Axis)
  have h (i : Fin n) : (∑ r, ∑ s, g i r s) =
      ∑ p : Axis × Axis, g i p.1 p.2 := (Fintype.sum_prod_type (fun p : Axis × Axis => g i p.1 p.2)).symm
  simp_rw [h]
  rw [Fintype.prod_sum (κ := fun _ => Axis × Axis) (fun i p => g i p.1 p.2)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

def sourceFactor (c : Constants) (a : SourceTensor) (v : Label) (k w : Space3) : ℂ :=
  ∑ i, ∑ j,
    ((routed a i j).map (derivativeFactor w)).prod *
    ((localDeriv a i j).map (derivativeFactor k)).prod *
    analyze (baseSlot c a (terminal a i j) v) k

theorem map_routed (a : SourceTensor) (x y : E) (f : E → Axis) :
    (routed a x y).map f = routed a (f x) (f y) := by cases a <;> rfl

theorem map_terminal (a : SourceTensor) (x y : E) (f : E → Axis) :
    (terminal a x y).map f = terminal a (f x) (f y) := by cases a <;> rfl

theorem map_local (a : SourceTensor) (x y : E) (f : E → Axis) :
    (localDeriv a x y).map f = localDeriv a (f x) (f y) := by cases a <;> rfl

theorem Pattern.ports_vertex (F : Pattern n) (t : Fin n → Fin n) (c : Constants)
    (v : Fin n → Label) (k : Momenta n) :
    (F.ports t).vertex c v k = ∏ i, sourceFactor c (F.field i) (v i) (k i) (k (t i)) := by
  unfold sourceFactor
  rw [← edge_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [ports,List.map_append,List.prod_append,prod_mul_distrib]
  rw [prod_incoming _ _ (fun j => derivativeFactor (k j) ∘ a)]
  simp only [← List.map_map,map_local,map_routed,map_terminal]

end QG.Approximation
