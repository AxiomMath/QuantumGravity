import QG.Scalar.Scattering.Trees.Expansion.FastTreeStage

/-! A split appends the daughter labels and preserves the marked fibre. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

private theorem image_cons {m : ℕ} (a : Fin 7) (f : Fin m → Fin 7) :
    Finset.univ.image (Fin.cons a f) = insert a (Finset.univ.image f) := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  exact or_congr eq_comm Iff.rfl

private theorem image_tail {m : ℕ} {f : Fin (m+1) → Fin 7} (hf : Function.Injective f) :
    Finset.univ.image (Fin.tail f) = (Finset.univ.image f).erase (f 0) := by
  rw [← Fin.cons_self_tail f, image_cons, Fin.tail_cons, Fin.cons_zero, Finset.erase_insert]
  intro hm
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
  exact Fin.succ_ne_zero k (hf hk)

namespace FastTreeStage

/-- A split that gains one tensor extends the trace, retaining the previous clock and mark. -/
theorem split {c : Constants} {D : RareGapCut} {r t : ℕ → ℝ} {U : ℕ → Sector 2}
    {n m : ℕ} {b : Bool} {i : Spins m} {v : ℕ → Shell (m+1) → ℂ} {x y d : Component}
    (T : FastTreeStage c D r t U n b (Fin.cons d i) v) (V : FastTreeVertex) (hN : T.N + 2 ≤ 7)
    (h : (x = sc ∧ y ≠ sc ∧ d = sc) ∨ (x ≠ sc ∧ y = sc ∧ d = sc) ∨
      (x ≠ sc ∧ y ≠ sc ∧ d ≠ sc)) :
    Nonempty (FastTreeStage c D r t U (n+1) b (Fin.cons x (Fin.cons y i))
      (fun j k => V.kernel c (lateShear c).cut D j x y d (k 0,k 1) * v j (fastTreeIncident k))) := by
  let a := fastTreeNext T.N
  let a' := fastTreeNext (T.N+1)
  let parent := T.l 0
  let e : FastTreeEvent := ⟨⟨a,a',parent⟩,⟨V,false⟩,decide (y = sc)⟩
  let l : Fin (m+2) → Fin 7 := Fin.cons e.first (Fin.cons e.second (Fin.tail T.l))
  let s : Spins 7 := fun q => if q = e.first then x else if q = e.second then y else T.s q
  let S := if parent ∈ T.S then insert a (T.S.erase parent) else T.S
  let K (j : ℕ) (k : Shell (m+2)) := V.kernel c (lateShear c).cut D j x y d (k 0,k 1)
  let f (j : ℕ) (k : Shell (m+2)) (p : Space3) := K j k * T.f j (fastTreeIncident k) p
  have hav : a.val = T.N := Nat.mod_eq_of_lt (by omega)
  have ha'v : a'.val = T.N+1 := Nat.mod_eq_of_lt (by omega)
  have haa' : a ≠ a' := by
    intro heq
    have := congrArg Fin.val heq
    omega
  have horder : (e.first = a ∧ e.second = a') ∨ (e.first = a' ∧ e.second = a) := by
    by_cases hy : y = sc
    · exact Or.inr (by simp [e, FastTreeEvent.first, FastTreeEvent.second, hy])
    · exact Or.inl (by simp [e, FastTreeEvent.first, FastTreeEvent.second, hy])
  have hdiff : e.first ≠ e.second := by
    rcases horder with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rwa [hx, hy]
    · simpa only [hx, hy] using haa'.symm
  have hfresh (q : Fin 7) (hq : q.val < T.N) : q ≠ e.first ∧ q ≠ e.second := by
    have hne : q ≠ a := fun heq => by
      have := congrArg Fin.val heq
      omega
    have hne' : q ≠ a' := fun heq => by
      have := congrArg Fin.val heq
      omega
    rcases horder with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨hx ▸ hne, hy ▸ hne'⟩
    · exact ⟨hx ▸ hne', hy ▸ hne⟩
  have hsold (q : Fin 7) (hq : q.val < T.N) : s q = T.s q := by
    obtain ⟨hqx,hqy⟩ := hfresh q hq
    simp only [s, hqx, hqy, ↓reduceIte]
  obtain ⟨hslots,hzero,hone,hevenOld,hevalOld⟩ := T.extend s hsold
  have hsx : s e.first = x := by simp [s]
  have hsy : s e.second = y := by simp [s, hdiff.symm]
  have hsp : s parent = d := congrFun hslots 0
  have hslots' : s ∘ l = Fin.cons x (Fin.cons y i) := by
    funext k
    refine Fin.cases hsx (fun k' => Fin.cases hsy (fun q => ?_) k') k
    exact congrFun hslots q.succ
  have hinj : Function.Injective l := by
    apply Fin.cons_injective_of_injective
    · rw [Fin.range_cons, Set.mem_insert_iff]
      exact not_or.mpr ⟨hdiff, fun ⟨k,hk⟩ => (hfresh _ (T.born k.succ)).1 hk⟩
    · apply Fin.cons_injective_of_injective
      · exact fun ⟨k,hk⟩ => (hfresh _ (T.born k.succ)).2 hk
      · exact T.inj.comp (Fin.succ_injective _)
  have himage : Finset.univ.image l =
      insert a (insert a' ((Finset.univ.image T.l).erase parent)) := by
    simp only [l, image_cons, image_tail T.inj]
    rcases horder with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx, hy]
    · rw [hx, hy, Finset.insert_comm]
  have htrace : FastTreeTrace (T.N+2) (Finset.univ.image l) S ((e :: T.H).map FastTreeEvent.node) := by
    rw [himage]
    exact T.trace.split (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (m+1))))
  have hnotS {q : Fin 7} (hq : T.N ≤ q.val) : q ∉ T.S :=
    fun hmem => Nat.not_lt_of_ge hq (T.trace.born.1 _ (T.trace.born.2.2 hmem))
  have haS : a ∉ T.S := hnotS (by omega)
  have ha'S : a' ∉ T.S := hnotS (by omega)
  have hfirstS : a ∈ S ↔ d = sc := by
    have hpS : parent ∈ T.S ↔ d = sc := T.scalar 0
    by_cases hp : parent ∈ T.S
    · rw [← hpS]
      simp [S, hp]
    · rw [← hpS]
      simp [S, hp, haS]
  have hsecondS : a' ∉ S := by
    by_cases hp : parent ∈ T.S <;> simp [S, hp, haa'.symm, ha'S]
  have hnewS : (e.first ∈ S ↔ x = sc) ∧ (e.second ∈ S ↔ y = sc) := by
    rcases h with ⟨hx,hy,hd⟩ | ⟨hx,hy,hd⟩ | ⟨hx,hy,hd⟩ <;>
      simp [e, FastTreeEvent.first, FastTreeEvent.second, hx, hy, hd, hfirstS, hsecondS]
  have htailS (k : Fin m) : T.l k.succ ∈ S ↔ i k = sc := by
    have hp : T.l k.succ ≠ parent := fun heq => Fin.succ_ne_zero k (T.inj heq)
    have ha : T.l k.succ ≠ a := fun heq => by
      have hk := T.born k.succ
      have hv := congrArg Fin.val heq
      omega
    by_cases hmem : parent ∈ T.S <;> simpa [S, hmem, ha, hp] using T.scalar k.succ
  have hScard : S.card = T.S.card := by
    by_cases hp : parent ∈ T.S
    · change (if parent ∈ T.S then insert a (T.S.erase parent) else T.S).card = T.S.card
      rw [ite_eq_left hp, Finset.card_insert_of_notMem (fun hm => haS (Finset.mem_erase.mp hm).2),
        Finset.card_erase_add_one hp]
    · simp [S, hp]
  have hparity : fastTreeEven x y d := by
    rcases h with ⟨hx,hy,hd⟩ | ⟨hx,hy,hd⟩ | ⟨hx,hy,hd⟩ <;> simp [fastTreeEven, hx, hy, hd]
  have hnewEven : e.Even s := by
    change fastTreeEven (s a) (s a') (s parent)
    rcases horder with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rwa [← hx, ← hy, hsx, hsy, hsp]
    · rw [← hx, ← hy, hsy, hsx, hsp]
      simpa only [fastTreeEven, Nat.add_comm (if x = sc then 1 else 0)] using hparity
  refine ⟨{
    N := T.N+2
    H := e :: T.H
    s := s
    l := l
    S := S
    d := T.d
    C := T.C
    f := f
    trace := htrace
    size := by have := T.size; omega
    length := by simp [T.length]
    initial := by omega
    inj := hinj
    slots := hslots'
    zero := hzero
    one := hone
    even := ?_
    scalar := ?_
    count := by rw [hScard]; have := T.count; omega
    rank := T.rank.imp (by omega) (by omega)
    early := T.early
    mark := ?_
    before := ?_
    after := ?_
    eval := ?_}⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hnewEven
    · exact hevenOld q hq
  · intro k
    refine Fin.cases hnewS.1 (fun k' => Fin.cases hnewS.2 htailS k') k
  · intro q hq hlt
    rcases List.mem_cons.mp hq with rfl | hq
    · change a.val < parent.val at hlt
      have hp := T.born (0 : Fin (m+1))
      change parent.val < T.N at hp
      omega
    · obtain ⟨hm, hd⟩ := T.mark q hq hlt
      exact ⟨by omega, hd⟩
  · intro hm j k p
    change K j k * T.f j (fastTreeIncident k) p = K j k * v j (fastTreeIncident k)
    rw [T.before (by omega) j (fastTreeIncident k) p]
  · intro hm j k
    change K j k * v j (fastTreeIncident k) = ∫ p, K j k * T.f j (fastTreeIncident k) p
    rw [T.after (by omega) j (fastTreeIncident k), integral_const_mul]
  · intro j g hg
    have hgOld : fastTreeConserves T.H g := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hincident : fastTreeIncident (g ∘ l) = g ∘ T.l := by
      funext k
      refine Fin.cases ?_ (fun _ => rfl) k
      change g e.first + g e.second = g parent
      have hsum := hg e List.mem_cons_self
      change g a + g a' = g parent at hsum
      rcases horder with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · simpa only [hx, hy] using hsum
      · simpa only [hx, hy, add_comm (g a')] using hsum
    have hvalue : e.value c D j s g = K j (g ∘ l) := by
      change V.kernel c (lateShear c).cut D j (s e.first) (s e.second) (s parent)
        (g e.first,g e.second) = _
      rw [hsx, hsy, hsp]
      rfl
    change K j (g ∘ l) * T.f j (fastTreeIncident (g ∘ l)) (g T.d) = _
    rw [hincident, hevalOld j g hgOld]
    simp only [List.map_cons, List.prod_cons, hvalue, mul_assoc]

end FastTreeStage

end QG.Scalar.Scattering
