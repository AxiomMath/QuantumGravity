import QG.Geometry.Constraints.Arity

/-! Wire the numbered slots by pairing the two occurrences of each edge label. In the flat inverse metric, summing over all slot indices reduces exactly to one index per edge. -/

noncomputable section
open Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {E : Type} {n : ℕ}

theorem countP_ofFn {α : Type} (p : α → Bool) (v : Fin n → α) :
    (List.ofFn v).countP p = ∑ i, if p (v i) then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih,add_comm]

theorem endpoints [DecidableEq E] {l : List E} (twice : ∀ e, l.count e = 2)
    (hl : l.length = n) : ∃ b : Fin n ≃ E × Bool,
      List.ofFn (fun j => (b j).1) = l := by
  let f := fun i : Fin n => l.get (i.cast hl.symm)
  have he : List.ofFn f = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  have hc (e : E) : Fintype.card {i | f i = e} = Fintype.card Bool := by
    rw [Fintype.card_bool,← twice e,← he,List.count_eq_countP,countP_ofFn,
      Fintype.card_subtype,card_filter]
    simp
  let b := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun e => Fintype.equivOfCardEq (hc e))
  exact ⟨b,he⟩

def mate (b : Fin n ≃ E × Bool) (j : Fin n) := b.symm ((b j).1,!(b j).2)

theorem mate_involutive (b : Fin n ≃ E × Bool) : Function.Involutive (mate b) := by
  intro j
  simp [mate]

theorem mate_ne (b : Fin n ≃ E × Bool) (j : Fin n) : mate b j ≠ j := by
  intro h
  have he := congrArg (fun i => (b i).2) h
  simp [mate] at he

def pairPermutation (b : Fin n ≃ E × Bool) : Equiv.Perm (Fin n) :=
  (mate_involutive b).toPerm

variable {j : ℕ} {ν : Contraction j} {b : Fin (slots ν.factors) ≃ E × Bool}

def edgeValues (b : Fin n ≃ E × Bool) (u : E → Axis) (i : Fin n) := u (b i).1

theorem edge_injective (b : Fin n ≃ E × Bool) : Function.Injective (edgeValues b) := by
  intro u v h
  funext e
  simpa [edgeValues] using congrFun h (b.symm (e,false))

theorem edge_unit (hb : ν.pair = pairPermutation b) (u : E → Axis) :
    pairWeight ν (edgeValues b u) 1 = 1 := by
  apply prod_eq_one
  intro i _
  split
  · have hm : edgeValues b u (ν.pair i) = edgeValues b u i := by
      rw [hb]
      change u (b (mate b i)).1 = u (b i).1
      rw [mate,Equiv.apply_symm_apply]
    change (1 : Mat3) (edgeValues b u i) (edgeValues b u (ν.pair i)) = 1
    rw [hm]
    exact Matrix.one_apply_eq _
  rfl

theorem weight_agree {a : Assignment ν} (ha : pairWeight ν a 1 ≠ 0) (i) :
    a (ν.pair i) = a i := by
  have h (j) (hj : j < ν.pair j) : a j = a (ν.pair j) := by
    by_contra hn
    apply ha
    exact prod_eq_zero (mem_univ j) (by simp [hj,hn])
  rcases lt_or_gt_of_ne (ν.distinct i) with hi|hi
  · simpa only [ν.paired i] using h (ν.pair i) (by rwa [ν.paired])
  exact (h i hi).symm

theorem weight_range (hb : ν.pair = pairPermutation b) {a : Assignment ν}
    (ha : pairWeight ν a 1 ≠ 0) : ∃ u, edgeValues b u = a := by
  refine ⟨fun e => a (b.symm (e,false)),?_⟩
  funext i
  change a (b.symm ((b i).1,false)) = a i
  by_cases hi : (b i).2 = false
  · rw [← hi, Prod.mk.eta, Equiv.symm_apply_apply]
  have ht : (b i).2 = true := by simpa using hi
  have h := weight_agree ha i
  rw [hb] at h
  change a (mate b i) = a i at h
  simpa only [mate,ht,Bool.not_true] using h

theorem flat_sum [Fintype E] [DecidableEq E] (hb : ν.pair = pairPermutation b) (F : Assignment ν → ℝ) :
    (∑ a, pairWeight ν a 1 * F a) = ∑ u : E → Axis, F (edgeValues b u) := by
  classical
  symm
  refine sum_bij_ne_zero (fun u _ _ => edgeValues b u) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ he => edge_injective b he) ?_ ?_
  · intro a _ ha
    obtain ⟨u,rfl⟩ := weight_range hb (left_ne_zero_of_mul ha)
    exact ⟨u,mem_univ _,right_ne_zero_of_mul ha,rfl⟩
  intro u _ _
  rw [edge_unit hb,one_mul]

end QG.Approximation
