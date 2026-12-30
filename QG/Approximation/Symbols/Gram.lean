import QG.Approximation.Symbols.Vertices
import QG.Approximation.Symbols.Incoming

/-! Append a Gram entry to a leading symbol by contracting two new spatial derivatives. They may land on the same slot. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

theorem derivative_coordinate (k : Space3) (j : Axis) :
    derivativeFactor k j = Complex.I * k j := by
  simp [derivativeFactor,axis,EuclideanSpace.inner_single_right]

theorem derivative_pair (k l : Space3) :
    ∑ j, derivativeFactor k j * derivativeFactor l j = -(⟪k,l⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [derivative_coordinate,derivative_coordinate,real_inner_eq_re_inner]
  simp only [RCLike.inner_apply,conj_trivial,RCLike.re_to_real,Complex.ofReal_mul]
  rw [mul_mul_mul_comm,Complex.I_mul_I]
  ring

namespace Ports
variable {n : ℕ} {F : Pattern n} {E : Type} [DecidableEq E] (p : Ports F E)
  (r s : Fin n)

omit [DecidableEq E] in
theorem absent_count {A : Type} [DecidableEq A] {a : A} (f : E → A)
    (h : ∀ e, f e ≠ a) (l : List E) :
    (l.map f).count a = 0 :=
  List.count_eq_zero.mpr fun he => by
    obtain ⟨x,_,he⟩ := List.mem_map.mp he
    exact h x he

theorem inj_count {A : Type} [DecidableEq A] (f : E → A) (h : Function.Injective f)
    (l : List E) (e : E) :
    (l.map f).count (f e) = l.count e :=
  List.count_map_of_injective _ f h e

def extend : Ports F (Option E) where
  deriv i := deliver r i [none] ++ deliver s i [none] ++ (p.deriv i).map some
  base i := (p.base i).map some
  rank i := (List.length_map _).trans (p.rank i)
  twice e := by
    simp only [List.count_append,sum_add_distrib,count_deliver]
    cases e with
    | none =>
      simp only [absent_count some (fun _ : E => Option.some_ne_none _)]
      simp
    | some e =>
      simp only [inj_count some (Option.some_injective _)]
      have he := p.twice e
      simp only [List.count_append,sum_add_distrib] at he
      simpa using he

theorem extend_length (i : Fin n) : ((p.extend r s).deriv i).length =
    (if i = r then 1 else 0) + (if i = s then 1 else 0) + (p.deriv i).length := by
  simp only [extend,deliver,List.length_append,List.length_map]
  split_ifs <;> rfl

variable [Fintype E]

theorem extend_vertex (c : Constants) (v : Fin n → Label) (k : Momenta n) :
    (p.extend r s).vertex c v k = -(⟪k r,k s⟫_ℝ:ℂ) * p.vertex c v k := by
  let g := fun (i : Fin n) (a : Option E → Axis) => derivativeFactor (k i) ∘ a
  rw [vertex,← derivative_pair,vertex,sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (fun a u => derivativeFactor (k r) a * derivativeFactor (k s) a *
    ∏ i, ((p.deriv i).map (derivativeFactor (k i) ∘ u)).prod *
      analyze (baseSlot c (F.field i) ((p.base i).map u) (v i)) (k i))]
  refine Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option E => Axis)) _ _
    (fun a => ?_)
  simp only [extend,List.map_append,List.prod_append,List.map_map,prod_mul_distrib]
  rw [prod_deliver r [none] (fun i => g i a),prod_deliver s [none] (fun i => g i a)]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  rfl

end Ports
end QG.Approximation
