import QG.Scalar.Scattering.Trees.Expansion.FastTreeStage

/-! The unique scalar join in a traced branch. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

private theorem stageJoin_image_cons {m : ℕ} (a : Fin 7) (l : Fin m → Fin 7) :
    Finset.univ.image (Fin.cons a l) = insert a (Finset.univ.image l) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

/-- Conjugating the kernel at the join fixes its two actual daughter
arguments while the trace records the same daughters chronologically. -/
theorem FastTreeStage.join {c D r t U} {n m : ℕ} {b : Bool} {i : Spins m}
    {v : ℕ → Shell (m+2) → ℂ} {x y d : Component}
    (T : FastTreeStage c D r t U n b (Fin.cons x (Fin.cons y i)) v) (V : FastTreeVertex)
    (hN : T.N + 1 ≤ 7) (hx : x = sc) (hy : y = sc) (hd : d ≠ sc) :
    Nonempty (FastTreeStage c D r t U (n+1) b (Fin.cons d i) (fun j k =>
      ∫ p : Space3, conj (V.kernel c (lateShear c).cut D j x y d (p,k 0 - p)) *
        v j (fastTreeDaughters k p))) := by
  let a := T.l 0
  let b₀ := T.l 1
  let p₀ := fastTreeNext T.N
  let l₀ (k : Fin m) := T.l k.succ.succ
  let l' : Fin (m+1) → Fin 7 := Fin.cons p₀ l₀
  let s' := Function.update T.s p₀ d
  let K (j : ℕ) := V.kernel c (lateShear c).cut D j x y d
  let W (j : ℕ) (k : Shell (m+1)) (p : Space3) :=
    conj (K j (p,k 0-p)) * v j (fastTreeDaughters k p)
  have hab : a ≠ b₀ := by
    intro he
    have hSlotsEqual : (0 : Fin (m+2)) = (0 : Fin (m+1)).succ := T.inj he
    exact Fin.succ_ne_zero _ hSlotsEqual.symm
  have haS : a ∈ T.S := (T.scalar 0).2 hx
  have hbS : b₀ ∈ T.S := (T.scalar 1).2 hy
  have hSub : ({a,b₀} : Finset (Fin 7)) ⊆ T.S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact haS
    · exact hbS
  have hPairCard : ({a,b₀} : Finset (Fin 7)).card = 2 := by simp [hab]
  have hLB := Finset.card_le_card hSub
  rw [hPairCard] at hLB
  have hm : m = n := by
    have hCount := T.count
    rcases T.rank with hh | hh <;> omega
  have hnBefore : m+2 ≠ n := by omega
  have hPair : T.S = {a,b₀} := by
    apply (Finset.eq_of_subset_of_card_le hSub ?_).symm
    rw [hPairCard]
    have hCount := T.count
    omega
  have hpVal : p₀.val = T.N := by
    change T.N % 7 = T.N
    exact Nat.mod_eq_of_lt (by omega)
  have hFresh (j : Fin (m+2)) : p₀ ≠ T.l j := by
    intro he
    have hj := T.born j
    rw [← he, hpVal] at hj
    exact (lt_irrefl _ hj)
  have hs' (j : Fin 7) (hj : j.val < T.N) : s' j = T.s j := by
    apply Function.update_of_ne
    intro he
    rw [he, hpVal] at hj
    exact (lt_irrefl _ hj)
  obtain ⟨hSlots, hZero, hOne, hEven, hEval⟩ := T.extend s' hs'
  have haSpin : s' a = x := congrFun hSlots 0
  have hbSpin : s' b₀ = y := congrFun hSlots 1
  have hpSpin : s' p₀ = d := Function.update_self p₀ d T.s
  have hSlots' : s' ∘ l' = Fin.cons d i := by
    funext j
    cases j using Fin.cases with
    | zero => exact hpSpin
    | succ j => exact congrFun hSlots j.succ.succ
  have hInj' : Function.Injective l' := by
    intro j k he
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (hFresh k.succ.succ he).elim
    | succ j =>
      cases k using Fin.cases with
      | zero => exact (hFresh j.succ.succ he.symm).elim
      | succ k => exact Fin.succ_inj.mp (T.inj he)
  have hTailA (j : Fin m) : a ≠ l₀ j := by
    intro he
    exact Fin.succ_ne_zero j.succ (T.inj he).symm
  have hTailB (j : Fin m) : b₀ ≠ l₀ j := by
    intro he
    have he' : (0 : Fin (m+1)).succ = j.succ.succ := T.inj he
    exact Fin.succ_ne_zero j (Fin.succ_inj.mp he').symm
  have hAFree : a ∉ Finset.univ.image l₀ := by
    intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    exact hTailA j hj.symm
  have hBFree : b₀ ∉ Finset.univ.image l₀ := by
    intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    exact hTailB j hj.symm
  have hOldLabels : T.l = Fin.cons a (Fin.cons b₀ l₀) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases <;> rfl
  have hErase : (((Finset.univ.image T.l).erase a).erase b₀) = Finset.univ.image l₀ := by
    rw [hOldLabels, stageJoin_image_cons, stageJoin_image_cons,
      Finset.erase_insert (by simp [hab, hAFree]), Finset.erase_insert hBFree]
  have hEraseSwap : (((Finset.univ.image T.l).erase b₀).erase a) = Finset.univ.image l₀ := by
    rw [← hErase]
    ext j
    simp only [Finset.mem_erase]
    tauto
  let e : FastTreeEvent :=
    if a < b₀ then ⟨⟨a,b₀,p₀⟩,⟨V,true⟩,false⟩ else ⟨⟨b₀,a,p₀⟩,⟨V,true⟩,true⟩
  have hEvent :
      e.node.fst < e.node.snd ∧ e.node.parent = p₀ ∧ e.arrow = ⟨V,true⟩ ∧
      e.first = a ∧ e.second = b₀ ∧
      ((e.node.fst = a ∧ e.node.snd = b₀) ∨ (e.node.fst = b₀ ∧ e.node.snd = a)) := by
    by_cases hlt : a < b₀
    · have he : e = ⟨⟨a,b₀,p₀⟩,⟨V,true⟩,false⟩ := ite_eq_left hlt
      rw [he]
      exact ⟨hlt, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have he : e = ⟨⟨b₀,a,p₀⟩,⟨V,true⟩,true⟩ := ite_eq_right hlt
      rw [he]
      exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) hab.symm, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨hOrd, hParent, hArrow, hFirst, hSecond, hOrder⟩ := hEvent
  have hPair' : T.S = {e.node.fst,e.node.snd} := by
    rcases hOrder with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, hPair]
    · rw [h₁, h₂, hPair]
      exact Finset.pair_comm _ _
  have hErase' : (((Finset.univ.image T.l).erase e.node.fst).erase e.node.snd) =
      Finset.univ.image l₀ := by
    rcases hOrder with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, hErase]
    · rw [h₁, h₂, hEraseSwap]
  have hMark : a = e.node.fst ∨ a = e.node.snd := by
    rcases hOrder with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · exact Or.inl h₁.symm
    · exact Or.inr h₂.symm
  have hTrace : FastTreeTrace (T.N+1) (Finset.univ.image l') ∅
      ((e :: T.H).map FastTreeEvent.node) := by
    have ht := T.trace.join hOrd hPair'
    rw [hErase'] at ht
    have hNode : (⟨e.node.fst,e.node.snd,p₀⟩ : FastTreeNode) = e.node := by
      rw [← hParent]
    rw [hNode] at ht
    simpa only [l', p₀, stageJoin_image_cons, List.map_cons] using ht
  have hEvenNew : e.Even s' := by
    unfold FastTreeEvent.Even
    rw [hParent, hpSpin]
    rcases hOrder with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [h₁, h₂, haSpin, hbSpin, hx, hy] <;>
      simp [fastTreeEven, hd]
  have hNoScalar (j : Fin m) : i j ≠ sc := by
    intro he
    have hj : l₀ j ∈ T.S := (T.scalar j.succ.succ).2 he
    rw [hPair] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h₁ | h₂
    · exact hTailA j h₁.symm
    · exact hTailB j h₂.symm
  refine ⟨{
    N := T.N+1
    H := e :: T.H
    s := s'
    l := l'
    S := ∅
    d := a
    C := T.C
    f := W
    trace := hTrace
    size := by have hs := T.size; omega
    length := by simp [T.length]
    initial := by have hi := T.initial; omega
    inj := hInj'
    slots := hSlots'
    zero := hZero
    one := hOne
    even := ?_
    scalar := ?_
    count := by simp [hm]
    rank := Or.inl (by omega)
    early := T.early
    mark := ?_
    before := ?_
    after := fun _ _ _ => rfl
    eval := ?_ }⟩
  · intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hEvenNew
    · exact hEven e' he'
  · intro j
    cases j using Fin.cases with
    | zero => simp [hd]
    | succ j => simp [hNoScalar j]
  · intro e' he' ho
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨by omega, hMark⟩
    · exact (hnBefore (T.mark e' he' ho).1).elim
  · intro hne
    exact (hne (by omega)).elim
  · intro j g hg
    have hCon : g a + g b₀ = g p₀ := by
      have he := hg e List.mem_cons_self
      rw [hParent] at he
      rcases hOrder with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rwa [h₁, h₂] at he
      · rwa [h₁, h₂, add_comm (g b₀) (g a)] at he
    have hDiff : g p₀ - g a = g b₀ := by
      rw [← hCon]
      abel
    have hDaughters : fastTreeDaughters (g ∘ l') (g a) = g ∘ T.l := by
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => exact hDiff
        | succ k => rfl
    have hValue : e.value c D j s' g = conj (K j (g a,g b₀)) := by
      simp only [FastTreeEvent.value, hArrow, hFirst, hSecond, hParent, haSpin, hbSpin,
        hpSpin, K, ite_true]
    have hOld : fastTreeConserves T.H g :=
      fun e' he' => hg e' (List.mem_cons_of_mem _ he')
    change conj (K j (g a,g p₀-g a)) * v j (fastTreeDaughters (g ∘ l') (g a)) = _
    rw [hDiff, hDaughters, ← T.before hnBefore j (g ∘ T.l) (g T.d), hEval j g hOld]
    simp only [List.map_cons, List.prod_cons, hValue]
    ring

end QG.Scalar.Scattering
