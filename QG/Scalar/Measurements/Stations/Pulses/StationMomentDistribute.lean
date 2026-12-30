import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn

/-! Distributivity for a chronological product in a possibly noncommutative semiring. -/

noncomputable section
open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α β ι A : Type} [Fintype α] [Fintype β] [Fintype ι] [Semiring A]

private theorem stationMomentDistributeFin {n : ℕ} (u : Fin n → α → A) :
    (List.ofFn (fun b => ∑ t, u b t)).reverse.prod =
      ∑ f : Fin n → α, (List.ofFn (fun b => u b (f b))).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    have hsplit :
        (∑ f : Fin (n+1) → α, (List.ofFn (fun b => u b (f b))).reverse.prod) =
          ∑ p : α × (Fin n → α),
            (List.ofFn (fun b => u b.succ (p.2 b))).reverse.prod * u 0 p.1 := by
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      simp [e, List.ofFn_succ, List.reverse_cons, List.prod_append]
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, ih, hsplit, Fintype.sum_prod_type_right]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem stationMomentDistribute (l : List β) (hl : l.Nodup) (hc : ∀ j, j ∈ l)
    (u : β → α → A) :
    (l.map (fun b => ∑ t, u b t)).reverse.prod =
      ∑ f : β → α, (l.map (fun b => u b (f b))).reverse.prod := by
  let e := List.Nodup.getEquivOfForallMemList l hl hc
  have hmap (g : β → A) : List.ofFn (fun i => g (l.get i)) = l.map g := by
    rw [List.ofFn_comp', List.ofFn_get]
  calc
    _ = (List.ofFn (fun i => ∑ t, u (l.get i) t)).reverse.prod := by
      exact congrArg (fun w : List A => w.reverse.prod) (hmap (fun b => ∑ t, u b t)).symm
    _ = ∑ f : Fin l.length → α, (List.ofFn (fun i => u (l.get i) (f i))).reverse.prod :=
      stationMomentDistributeFin _
    _ = _ := by
      refine (Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl α)) _ _ fun f => ?_).symm
      exact congrArg (fun w : List A => w.reverse.prod) (hmap (fun b => u b (f b))).symm

theorem stationMomentExpand (l : List β) (hl : l.Nodup) (hc : ∀ j, j ∈ l)
    (u : β → (ι × Bool) → (ι × Bool) → A) :
    (l.map (fun b => ∑ i, ∑ j, u b i j)).reverse.prod =
      ∑ s : β × Bool → Bool, ∑ x : β × Bool → ι,
        (l.map (fun b => u b (x (b,false),s (b,false)) (x (b,true),s (b,true)))).reverse.prod := by
  let e : ((β × Bool → Bool) × (β × Bool → ι)) ≃ (β → (ι × Bool) × (ι × Bool)) :=
    { toFun := fun p b => ((p.2 (b,false),p.1 (b,false)), (p.2 (b,true),p.1 (b,true)))
      invFun := fun f =>
        (fun p => (if p.2 then (f p.1).2 else (f p.1).1).2,
         fun p => (if p.2 then (f p.1).2 else (f p.1).1).1)
      left_inv := by
        intro p
        apply Prod.ext <;> funext q <;> obtain ⟨b, t⟩ := q <;> cases t <;> rfl
      right_inv := by intro f; funext b; rfl }
  have hsum (b : β) :
      (∑ i, ∑ j, u b i j) = ∑ p : (ι × Bool) × (ι × Bool), u b p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : (ι × Bool) × (ι × Bool) => u b p.1 p.2)).symm
  calc
    _ = ∑ f : β → (ι × Bool) × (ι × Bool),
          (l.map (fun b => u b (f b).1 (f b).2)).reverse.prod := by
      simp_rw [hsum]
      exact stationMomentDistribute l hl hc _
    _ = ∑ p : (β × Bool → Bool) × (β × Bool → ι),
          (l.map (fun b =>
            u b (p.2 (b,false),p.1 (b,false)) (p.2 (b,true),p.1 (b,true)))).reverse.prod :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type _

end QG.Scalar.Measurements.Stations
