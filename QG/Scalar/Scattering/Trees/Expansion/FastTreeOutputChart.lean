import QG.Scalar.Scattering.Trees.Expansion.FastTreeTrace

/-! The terminal edge momenta and a marked daughter determine the
original four momenta of a traced three-vertex tree. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

private theorem fastTreeNext_val (n : ℕ) : (fastTreeNext n).val = n % 7 := rfl

private theorem fastTreeNext_val_of_lt {n : ℕ} (hn : n < 7) : (fastTreeNext n).val = n :=
  (fastTreeNext_val n).trans (Nat.mod_eq_of_lt hn)

namespace FastTreeTrace

/-- At each step the live slots and all recorded nodes are born, and
every live scalar label is also a live slot. -/
theorem born {n A S H} (h : FastTreeTrace n A S H) :
    (∀ i ∈ A, i.val < n) ∧
    (∀ e ∈ H, e.fst.val < n ∧ e.snd.val < n ∧ e.parent.val < n) ∧ S ⊆ A := by
  induction h with
  | start =>
    refine ⟨?_, by simp, fun _ hi => hi⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · decide
    · rw [Finset.mem_singleton.mp hi]
      decide
  | @split n A S H h d hd ih =>
    obtain ⟨hA, hH, hS⟩ := ih
    have h₀ : (fastTreeNext n).val < n+2 := (Nat.mod_le n 7).trans_lt (by omega)
    have h₁ : (fastTreeNext (n+1)).val < n+2 := (Nat.mod_le (n+1) 7).trans_lt (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h₀
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h₁
      exact (hA i (Finset.mem_erase.mp hi).2).trans (by omega)
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨h₀, h₁, (hA d hd).trans (by omega)⟩
      obtain ⟨h₀', h₁', h₂'⟩ := hH e he
      omega
    · by_cases hs : d ∈ S
      · rw [ite_eq_left hs]
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_insert_self _ _
        have hi' := Finset.mem_erase.mp hi
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hi'.1, hS hi'.2⟩))
      · rw [ite_eq_right hs]
        intro i hi
        have hid : i ≠ d := fun he => hs (he ▸ hi)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hid, hS hi⟩))
  | @join n A S H h x y hxy hs ih =>
    obtain ⟨hA, hH, hS⟩ := ih
    have hx : x.val < n := hA x (hS (by simp [hs]))
    have hy : y.val < n := hA y (hS (by simp [hs]))
    have hp : (fastTreeNext n).val < n+1 := (Nat.mod_le n 7).trans_lt (by omega)
    refine ⟨?_, ?_, Finset.empty_subset _⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      exact (hA i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).trans (by omega)
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hx.trans (by omega), hy.trans (by omega), hp⟩
      obtain ⟨h₀, h₁, h₂⟩ := hH e he
      omega

private theorem recover {n A S H} (h : FastTreeTrace n A S H) (g g' : Fin 7 → Space3) :
    n ≤ 7 →
    (∀ i ∈ A, g i = g' i) →
    (∀ e ∈ H, e.fst < e.parent → g e.fst = g' e.fst ∨ g e.snd = g' e.snd) →
    (∀ e ∈ H, g e.fst + g e.snd = g e.parent) →
    (∀ e ∈ H, g' e.fst + g' e.snd = g' e.parent) →
    ∀ i : Fin 7, i.val < n → g i = g' i := by
  induction h with
  | start =>
    intro _ hA _ _ _ i hi
    apply hA i
    have hcases : i = 0 ∨ i = 1 := by
      have hv : i.val = 0 ∨ i.val = 1 := by omega
      exact hv.imp (fun v => Fin.ext v) (fun v => Fin.ext v)
    rcases hcases with rfl | rfl <;> simp
  | @split n A S H h d hd ih =>
    intro hn hA hD hT hT' i hi
    let e : FastTreeNode := ⟨fastTreeNext n, fastTreeNext (n+1), d⟩
    have he : e ∈ e :: H := List.mem_cons_self
    have h₀ : g e.fst = g' e.fst := hA e.fst (by simp [e])
    have h₁ : g e.snd = g' e.snd := hA e.snd (by simp [e])
    have hParent : g d = g' d := (hT e he).symm.trans ((congrArg₂ (· + ·) h₀ h₁).trans (hT' e he))
    have hOld (b : Fin 7) (hb : b ∈ A) : g b = g' b := by
      by_cases hbd : b = d
      · simpa only [hbd] using hParent
      · exact hA b (by simp [hbd, hb])
    by_cases hiOld : i.val < n
    · exact ih (by omega) hOld
        (fun b hb => hD b (List.mem_cons_of_mem _ hb))
        (fun b hb => hT b (List.mem_cons_of_mem _ hb))
        (fun b hb => hT' b (List.mem_cons_of_mem _ hb)) i hiOld
    · have hcases : i.val = n ∨ i.val = n+1 := by omega
      rcases hcases with hv | hv
      · have heq : i = e.fst := Fin.ext (hv.trans (fastTreeNext_val_of_lt (by omega)).symm)
        rw [heq]
        exact h₀
      · have heq : i = e.snd := Fin.ext (hv.trans (fastTreeNext_val_of_lt (by omega)).symm)
        rw [heq]
        exact h₁
  | @join n A S H h x y hxy hs ih =>
    intro hn hA hD hT hT' i hi
    let e : FastTreeNode := ⟨x, y, fastTreeNext n⟩
    have he : e ∈ e :: H := List.mem_cons_self
    have hP : g e.parent = g' e.parent := hA e.parent (by simp [e])
    have hx : x.val < n := h.born.1 x (h.born.2.2 (by simp [hs]))
    have hOrd : e.fst < e.parent := by
      change x.val < (fastTreeNext n).val
      rwa [fastTreeNext_val_of_lt (by omega)]
    have hSum : g x + g y = g' x + g' y := (hT e he).trans (hP.trans (hT' e he).symm)
    have hBoth : g x = g' x ∧ g y = g' y := by
      rcases hD e he hOrd with hX | hY
      · change g x = g' x at hX
        rw [hX] at hSum
        exact ⟨hX, add_left_cancel hSum⟩
      · change g y = g' y at hY
        rw [hY] at hSum
        exact ⟨add_right_cancel hSum, hY⟩
    have hOld (b : Fin 7) (hb : b ∈ A) : g b = g' b := by
      by_cases hbx : b = x
      · simpa only [hbx] using hBoth.1
      by_cases hby : b = y
      · simpa only [hby] using hBoth.2
      exact hA b (by simp [hbx, hby, hb])
    by_cases hiOld : i.val < n
    · exact ih (by omega) hOld
        (fun b hb => hD b (List.mem_cons_of_mem _ hb))
        (fun b hb => hT b (List.mem_cons_of_mem _ hb))
        (fun b hb => hT' b (List.mem_cons_of_mem _ hb)) i hiOld
    · have hv : i.val = n := by omega
      have heq : i = e.parent := Fin.ext (hv.trans (fastTreeNext_val_of_lt (by omega)).symm)
      rw [heq]
      exact hP

/-- The outgoing slots and one daughter of every join form an injective
linear chart on the four-momentum shell. -/
theorem chart {A H} (h : FastTreeTrace 7 A ∅ H)
    (neg : Fin 7 → Bool) (π : Fin 7 → Fin 7) (hπ : Function.Injective π)
    (l : Fin 3 → Fin 7) (hl : Finset.univ.image l = A) (d : Fin 7)
    (hd : ∀ e ∈ H, e.fst < e.parent → d = e.fst ∨ d = e.snd)
    (ht : ∀ e ∈ H, ∀ k, fastTreeMomentum neg (π e.fst) k +
      fastTreeMomentum neg (π e.snd) k = fastTreeMomentum neg (π e.parent) k) :
    ∃ E : Shell 4 →ₗ[ℝ] Shell 3 × Space3, Function.Injective E ∧
      ∀ k, E k = (fastTreePacket neg (π ∘ l) k, fastTreeMomentum neg (π d) k) := by
  let P (i : Fin 7) : Shell 4 →ₗ[ℝ] Space3 :=
    if neg (π i) then -fastTreeLeg (π i) else fastTreeLeg (π i)
  let E : Shell 4 →ₗ[ℝ] Shell 3 × Space3 := (LinearMap.pi fun i => P (l i)).prod (P d)
  have hP (i : Fin 7) (k : Shell 4) : P i k = fastTreeMomentum neg (π i) k := by
    simp only [P, fastTreeMomentum]
    split <;> rfl
  have hE (k : Shell 4) : E k = (fastTreePacket neg (π ∘ l) k, fastTreeMomentum neg (π d) k) := by
    apply Prod.ext
    · funext i
      exact hP (l i) k
    · exact hP d k
  refine ⟨E, ?_, hE⟩
  intro k q hEq
  rw [hE, hE] at hEq
  have hLive (i : Fin 7) (hi : i ∈ A) : fastTreeMomentum neg (π i) k = fastTreeMomentum neg (π i) q := by
    rw [← hl] at hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    exact congrFun (congrArg Prod.fst hEq) a
  have hMark : fastTreeMomentum neg (π d) k = fastTreeMomentum neg (π d) q := congrArg Prod.snd hEq
  have hD (e : FastTreeNode) (he : e ∈ H) (ho : e.fst < e.parent) :
      fastTreeMomentum neg (π e.fst) k = fastTreeMomentum neg (π e.fst) q ∨
      fastTreeMomentum neg (π e.snd) k = fastTreeMomentum neg (π e.snd) q := by
    rcases hd e he ho with heq | heq
    · exact Or.inl (heq ▸ hMark)
    · exact Or.inr (heq ▸ hMark)
  have hAll (i : Fin 7) : fastTreeMomentum neg (π i) k = fastTreeMomentum neg (π i) q :=
    h.recover (fun i => fastTreeMomentum neg (π i) k) (fun i => fastTreeMomentum neg (π i) q)
      le_rfl hLive hD (fun e he => ht e he k) (fun e he => ht e he q) i i.isLt
  have hLeg (i : Fin 7) : fastTreeLeg i k = fastTreeLeg i q := by
    obtain ⟨b, rfl⟩ := Finite.surjective_of_injective hπ i
    have he := hAll b
    unfold fastTreeMomentum at he
    split at he
    · exact neg_injective he
    · exact he
  funext i
  fin_cases i
  · exact hLeg 0
  · exact hLeg 1
  · exact hLeg 2
  · exact hLeg 4

end FastTreeTrace

end QG.Scalar.Scattering
