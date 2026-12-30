import QG.Scalar.Scattering.Trees.Expansion.FastTreeEvent
import QG.Scalar.Scattering.Trees.Expansion.FastTreeRoutes

/-! Present a chronological trace in the layout coordinates, retaining kernel order. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

private theorem perm_of_image_eq {n : ℕ} {f g : Fin n → Fin 7}
    (hg : Function.Injective g) (h : Finset.univ.image g = Finset.univ.image f) :
    ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  have hw (i : Fin n) : ∃ j, f j = g i := by
    have hi : g i ∈ Finset.univ.image g := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [h] at hi
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  choose u hu using hw
  have hinj : Function.Injective u := fun i j hij =>
    hg ((hu i).symm.trans ((congrArg f hij).trans (hu j)))
  exact ⟨Equiv.ofBijective u ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, funext hu⟩

private theorem events_of_nodes {H : List FastTreeEvent} {a b d : FastTreeNode}
    (h : (H.map FastTreeEvent.node).Perm [a,b,d]) :
    ∃ x y z : FastTreeEvent, H.Perm [x,y,z] ∧ x.node = a ∧ y.node = b ∧ z.node = d := by
  have hp : Relation.Comp (fun l L => l = L.map FastTreeEvent.node) List.Perm [a,b,d] H := by
    rw [List.eq_map_comp_perm]
    exact h.symm
  obtain ⟨H', hmap, hperm⟩ := hp
  rcases H' with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨e, es⟩⟩⟩⟩ <;>
    simp at hmap
  exact ⟨x,y,z,hperm.symm,hmap.1.symm,hmap.2.1.symm,hmap.2.2.symm⟩

private def swapDaughters (F : FastTreeFork) : FastTreeFork := ⟨F.snd,F.fst,F.parent⟩

private def eventFork (π : Fin 7 → Fin 7) (e : FastTreeEvent) : FastTreeFork :=
  ⟨π e.first,π e.second,π e.node.parent⟩

private theorem eventFork_eq {π : Fin 7 → Fin 7} {e : FastTreeEvent} {F : FastTreeFork}
    (h : e.node.Maps π F) : eventFork π e = F ∨ eventFork π e = swapDaughters F := by
  rcases h with ⟨hp, ⟨hx,hy⟩ | ⟨hx,hy⟩⟩ <;> cases hr : e.reverse <;> cases F
  all_goals
    simp [eventFork, swapDaughters, FastTreeEvent.first, FastTreeEvent.second, hr, hp, hx, hy]

private theorem event_even {π : Fin 7 → Fin 7} {e : FastTreeEvent} {F : FastTreeFork}
    {s t : Spins 7} (hspin : ∀ i, t (π i) = s i) (h : e.node.Maps π F) (he : e.Even s) :
    F.Even t := by
  rcases h with ⟨hp, ⟨hx,hy⟩ | ⟨hx,hy⟩⟩
  · simpa only [FastTreeFork.Even, FastTreeEvent.Even, fastTreeEven, ← hx, ← hy, ← hp, hspin] using he
  · simpa only [FastTreeFork.Even, FastTreeEvent.Even, fastTreeEven, ← hx, ← hy, ← hp, hspin,
      Nat.add_comm (if s e.node.snd = sc then 1 else 0)] using he

private theorem eventFork_fits {π : Fin 7 → Fin 7} {e : FastTreeEvent} {F : FastTreeFork}
    {neg : Fin 7 → Bool} {u : Finset (Fin 7)}
    (h : e.node.Maps π F) (hf : F.Fits neg u) : (eventFork π e).Fits neg u := by
  rcases eventFork_eq h with he | he
  · exact he ▸ hf
  · rw [he]
    exact ⟨hf.distinct.symm, hf.snd, hf.fst, hf.parent, fun k =>
      (add_comm _ _).trans (hf.total k)⟩

private theorem eventFork_leaf {π : Fin 7 → Fin 7} {e : FastTreeEvent} {F : FastTreeFork}
    {t : Spins 7} (h : e.node.Maps π F) (hf : F.Leaf t) : (eventFork π e).Leaf t := by
  rcases eventFork_eq h with he | he
  · exact he ▸ hf
  · exact he ▸ ⟨hf.2,hf.1⟩

private theorem event_conserves {π : Fin 7 → Fin 7} {e : FastTreeEvent}
    {neg : Fin 7 → Bool} {u : Finset (Fin 7)} (h : (eventFork π e).Fits neg u) (k : Shell 4) :
    fastTreeMomentum neg (π e.node.fst) k + fastTreeMomentum neg (π e.node.snd) k =
      fastTreeMomentum neg (π e.node.parent) k := by
  cases hr : e.reverse <;>
    simpa only [eventFork, FastTreeFork.pair, FastTreeEvent.first, FastTreeEvent.second,
      hr, Bool.false_eq_true, ↓reduceIte, add_comm] using h.total k

private theorem event_value {π : Fin 7 → Fin 7} {s t : Spins 7}
    (hspin : ∀ i, t (π i) = s i) (e : FastTreeEvent) (c : Constants) (D : RareGapCut)
    (neg : Fin 7 → Bool) (j : ℕ) (k : Shell 4) :
    e.arrow.value c (lateShear c).cut D neg t (eventFork π e) j 1 k =
      e.value c D j s (fun i => fastTreeMomentum neg (π i) k) := by
  simp only [FastTreeArrow.value, FastTreeEvent.value, FastTreeFork.pair, FastTreeVertex.kernel,
    eventFork, hspin]

/-- The chronological trace determines a layout with the same ordered kernels and external legs. -/
theorem FastTreeTrace.present {H : List FastTreeEvent} {s : Spins 7} {l : Fin 3 → Fin 7}
    (h : FastTreeTrace 7 (Finset.univ.image l) ∅ (H.map FastTreeEvent.node))
    (hlen : H.length = 3) (hl : Function.Injective l) (h₀ : s 0 = sc) (h₁ : s 1 = sc)
    (ho : ∀ i, s (l i) ≠ sc) (he : ∀ e ∈ H, e.Even s) : FastTreePresentation H s l := by
  obtain ⟨L,π,hL,hπ,hin,hout,a,b,d,hperm,ha,hb,hd⟩ :=
    h.realized (by simpa only [List.length_map] using hlen)
  obtain ⟨x,y,z,hxyz,rfl,rfl,rfl⟩ := events_of_nodes hperm
  let t : Spins 7 := s ∘ Function.invFun π
  have ht (i : Fin 7) : t (π i) = s i := congrArg s (Function.leftInverse_invFun hπ i)
  have hstart : Finset.univ.image fastTreeStart = ({0,1} : Finset (Fin 7)) := by decide
  have hstart_inj : Function.Injective fastTreeStart := by decide
  obtain ⟨σ,hσ⟩ := perm_of_image_eq (hπ.comp hstart_inj) (f := L.input) (by
    rw [← Finset.image_image, hstart]
    exact hin)
  obtain ⟨τ,hτ⟩ := perm_of_image_eq (hπ.comp hl) (f := L.output) (by
    rw [← Finset.image_image]
    exact hout)
  have hscalar (i : Fin 2) : t (L.input i) = sc := by
    have hslot : L.input i = π (fastTreeStart (σ.symm i)) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hσ (σ.symm i)
    rw [hslot, ht]
    have hh (j : Fin 2) : s (fastTreeStart j) = sc := by
      fin_cases j
      · exact h₀
      · exact h₁
    exact hh _
  have htensor (i : Fin 3) : t (L.output i) ≠ sc := by
    have hslot : L.output i = π (l (τ.symm i)) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hτ (τ.symm i)
    rw [hslot, ht]
    exact ho _
  have hfit := hL.fits t hscalar htensor
    (event_even ht ha (he x (hxyz.symm.subset (by simp))))
    (event_even ht hb (he y (hxyz.symm.subset (by simp))))
  let L' : FastTreeLayout :=
    { L with left := eventFork π x, right := eventFork π y, middle := eventFork π z }
  have hfit' : L'.Fits t :=
    ⟨hfit.cover, eventFork_fits ha hfit.left, eventFork_fits hb hfit.right,
      eventFork_fits hd hfit.middle, eventFork_leaf ha hfit.first, eventFork_leaf hb hfit.second⟩
  refine ⟨L',π,t,x.arrow,y.arrow,z.arrow,σ,τ,hfit',hπ,funext ht,hσ,hτ,?_,?_⟩
  · intro k e hm
    have hm' := hxyz.mem_iff.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl
    · exact event_conserves hfit'.left k
    · exact event_conserves hfit'.right k
    · exact event_conserves hfit'.middle k
  · intro c D j k
    let value (e : FastTreeEvent) := e.value c D j s (fun i => fastTreeMomentum L.neg (π i) k)
    change x.arrow.value c (lateShear c).cut D L.neg t (eventFork π x) j 1 k *
      y.arrow.value c (lateShear c).cut D L.neg t (eventFork π y) j 1 k *
      z.arrow.value c (lateShear c).cut D L.neg t (eventFork π z) j 1 k = (H.map value).prod
    simp only [event_value ht]
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
      value] using (hxyz.map value).prod_eq.symm

end QG.Scalar.Scattering
