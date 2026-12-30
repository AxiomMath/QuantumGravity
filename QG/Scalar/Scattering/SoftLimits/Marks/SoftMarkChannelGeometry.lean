import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCross

/-! Spectator slots and the support geometry of a pair of stripped vertices. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Fields

open scoped Classical

private def markedShell (q : Shell 2) (k : Space3) : Shell 3 := ![q 0, q 1, k]

private theorem markedShell_insert (q : Shell 2) (k : Space3) :
    markedShell q k = Fin.insertNth (2 : Fin 3) k q := by
  funext i
  fin_cases i <;> rfl

private def removeSlot {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (a b : Fin (n+1)) :
    Equiv.Perm (Fin n) :=
  ((finSuccEquiv' a).symm.trans (π.trans (finSuccEquiv' b))).removeNone

private theorem removeSlot_apply {n : ℕ} (π : Equiv.Perm (Fin (n+1))) {a b : Fin (n+1)}
    (h : π a = b) (i : Fin n) : b.succAbove (removeSlot π a b i) = π (a.succAbove i) := by
  have hne : π (a.succAbove i) ≠ b := fun he =>
    Fin.succAbove_ne a i (π.injective (he.trans h.symm))
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
  let p := (finSuccEquiv' a).symm.trans (π.trans (finSuccEquiv' b))
  have hp : p (some i) = some j := by
    simp only [p, Equiv.trans_apply, finSuccEquiv'_symm_some, ← hj, finSuccEquiv'_succAbove]
  have h' := Equiv.removeNone_some p ⟨j, hp⟩
  rw [hp, Option.some.injEq] at h'
  rw [show removeSlot π a b i = j from h', hj]

private theorem insertNth_perm {n : ℕ} {P : Type*} (π : Equiv.Perm (Fin (n+1)))
    {a b : Fin (n+1)} (h : π a = b) (v : P) (u : Fin n → P) :
    (Fin.insertNth b v u) ∘ π = Fin.insertNth a v (u ∘ removeSlot π a b) := by
  funext i
  induction i using Fin.succAboveCases a with
  | x => simp only [Function.comp_apply, h, Fin.insertNth_apply_same]
  | p j =>
    simp only [Function.comp_apply, ← removeSlot_apply π h j, Fin.insertNth_apply_succAbove]

private def parentSlot : Fin 4 → Fin 3 := ![0, 0, 1, 2]

private theorem channel_parent_tail (v : Shell 4) {i : Fin 4} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    fastTreeIncident v (parentSlot i) = v i := by
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · rfl
  · rfl

private theorem channel_daughters_tail (v : Shell 3) (p : Space3) {i : Fin 3} (h : i ≠ 0) :
    fastTreeDaughters v p i.succ = v i := by
  fin_cases i
  · exact (h rfl).elim
  · rfl
  · rfl

private theorem channel_daughters_insert (q : Shell 2) (k p : Space3) {i : Fin 3} (hi : i ≠ 0) :
    fastTreeDaughters (Fin.insertNth i k q) p = Fin.insertNth i.succ k (fastTreeDaughters q p) := by
  fin_cases i
  · exact (hi rfl).elim
  · funext l; fin_cases l <;> rfl
  · funext l; fin_cases l <;> rfl

private theorem channel_incident_insert (q : Shell 3) (k : Space3) {i : Fin 4}
    (h0 : i ≠ 0) (h1 : i ≠ 1) :
    fastTreeIncident (Fin.insertNth i k q) = Fin.insertNth (parentSlot i) k (fastTreeIncident q) := by
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · funext l; fin_cases l <;> rfl
  · funext l; fin_cases l <;> rfl

private theorem channel_insert_head (q : Shell 3) (k : Space3) {i : Fin 4}
    (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Fin.insertNth (α := fun _ => Space3) i k q 0 = q 0 ∧
      Fin.insertNth (α := fun _ => Space3) i k q 1 = q 1 := by
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem channel_input_slot (U : ℕ → Shell 3 → ℂ) (j : ℕ) (H : ℝ)
    (hU : ∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖)
    (w : Shell 3) (σ : Equiv.Perm (Fin 3)) (hW : U j (w ∘ σ) ≠ 0)
    {i : Fin 3} (hi : ‖w i‖ ≤ H) : σ 2 = i := by
  have he : σ (σ.symm i) = i := σ.apply_symm_apply i
  generalize h : σ.symm i = l at he
  fin_cases l
  · change σ 0 = i at he
    exact ((hU _ hW 0).not_ge (by change ‖w (σ 0)‖ ≤ H; rwa [he])).elim
  · change σ 1 = i at he
    exact ((hU _ hW 1).not_ge (by change ‖w (σ 1)‖ ≤ H; rwa [he])).elim
  · exact he

private theorem channel_output_hard (q : Shell 2) (k : Space3) (H : ℝ)
    (h : ∀ i, H < ‖q i‖) {i : Fin 3} (hi : i ≠ 2) : H < ‖markedShell q k i‖ := by
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (hi rfl).elim

private theorem channel_off_diagonal (U : ℕ → Shell 3 → ℂ) (j : ℕ) (H : ℝ)
    (hU : ∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖)
    (q : Shell 2) (k : Space3) (hk : ‖k‖ ≤ H)
    (hOff : ∀ π : Equiv.Perm (Fin 2), U j (markedShell (q ∘ π) k) = 0)
    (π : Equiv.Perm (Fin 3)) : U j (markedShell q k ∘ π) = 0 := by
  by_contra hn
  have hπ : π 2 = 2 := channel_input_slot U j H hU (markedShell q k) π hn hk
  apply hn
  rw [markedShell_insert, insertNth_perm π hπ, ← markedShell_insert]
  exact hOff _

private def channelLocality (c : Constants) (D : RareGapCut) (j : ℕ) (L M H : ℝ) : Prop :=
  ∀ (A : SoftMarkArrow) (x y : Space3) (i l : Fin 3), A.value c D j 1 (x,y) ≠ 0 →
    (‖![x,y,x+y] i‖ ≤ L → ‖![x,y,x+y] l‖ ≤ M) ∧
    (‖![x,y,x+y] i‖ ≤ M → ‖![x,y,x+y] l‖ ≤ H)

private theorem channel_return (τ : Equiv.Perm (Fin 4))
    (hHead : (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0)) :
    ∃ χ : Equiv.Perm (Fin 3), ∀ (t : Shell 3) p,
      fastTreeIncident (fastTreeDaughters t p ∘ τ) = t ∘ χ := by
  have hcheck : ∀ a b d e : Fin 4, d ≠ a → d ≠ b → e ≠ a → e ≠ b → d ≠ e →
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) →
      (d = 2 ∧ e = 3) ∨ (d = 3 ∧ e = 2) := by decide
  have htail := hcheck (τ 0) (τ 1) (τ 2) (τ 3)
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) hHead
  have hsum (t : Shell 3) (p : Space3) :
      (fastTreeDaughters t p ∘ τ) 0 + (fastTreeDaughters t p ∘ τ) 1 = t 0 := by
    rcases hHead with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · simp only [Function.comp_apply, h0, h1]
      change p + (t 0 - p) = t 0
      abel
    · simp only [Function.comp_apply, h0, h1]
      change t 0 - p + p = t 0
      abel
  rcases htail with ⟨h2,h3⟩ | ⟨h2,h3⟩
  · refine ⟨Equiv.refl _, fun t p => ?_⟩
    funext i
    fin_cases i
    · exact hsum t p
    · change fastTreeDaughters t p (τ 2) = t 1
      rw [h2]
      rfl
    · change fastTreeDaughters t p (τ 3) = t 2
      rw [h3]
      rfl
  · refine ⟨Equiv.swap 1 2, fun t p => ?_⟩
    funext i
    fin_cases i
    · have he : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      change (fastTreeDaughters t p ∘ τ) 0 + (fastTreeDaughters t p ∘ τ) 1 =
        t (Equiv.swap 1 2 0)
      rw [he]
      exact hsum t p
    · change fastTreeDaughters t p (τ 2) = t (Equiv.swap 1 2 1)
      rw [h2, Equiv.swap_apply_left]
      rfl
    · change fastTreeDaughters t p (τ 3) = t (Equiv.swap 1 2 2)
      rw [h3, Equiv.swap_apply_right]
      rfl

private theorem channel_split_survives (c : Constants) (D : RareGapCut)
    (X Y : SoftMarkArrow) (U : ℕ → Shell 3 → ℂ)
    (σ ρ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin 4))
    (j : ℕ) (q : Shell 2) (k p : Space3) (L M H : ℝ)
    (hLM : L ≤ M) (hMH : M ≤ H) (hk : ‖k‖ ≤ L) (hq : ∀ i, H < ‖q i‖)
    (hU : ∀ h : Shell 3, U j h ≠ 0 → ∀ i : Fin 2, H < ‖h i.castSucc‖)
    (hOff : ∀ π : Equiv.Perm (Fin 2), U j (markedShell (q ∘ π) k) = 0)
    (hlocal : channelLocality c D j L M H)
    (hY : Y.value c D j 1 (p, (markedShell q k ∘ ρ) 0 - p) ≠ 0)
    (hX : let d := fastTreeDaughters (markedShell q k ∘ ρ) p ∘ τ
      X.value c D j 1 (d 0, d 1) ≠ 0)
    (hn : U j (fastTreeIncident (fastTreeDaughters (markedShell q k ∘ ρ) p ∘ τ) ∘ σ) ≠ 0) :
    let b := ρ.symm 2
    let e := τ.symm b.succ
    b ≠ 0 ∧ e ≠ 0 ∧ e ≠ 1 ∧ σ 2 = parentSlot e := by
  let b := ρ.symm 2
  let e := τ.symm b.succ
  let t := markedShell q k ∘ ρ
  let a := fastTreeDaughters t p
  let d := a ∘ τ
  let v := fastTreeIncident d
  have hb2 : ρ b = 2 := ρ.apply_symm_apply 2
  have htb : t b = k := by change markedShell q k (ρ b) = k; rw [hb2]; rfl
  have htHard (i : Fin 3) (hi : i ≠ b) : H < ‖t i‖ :=
    channel_output_hard q k H hq (fun h => hi (ρ.injective (h.trans hb2.symm)))
  have hparts : p + (t 0 - p) = t 0 := by abel
  change Y.value c D j 1 (p, t 0-p) ≠ 0 at hY
  change X.value c D j 1 (d 0, d 1) ≠ 0 at hX
  change U j (v ∘ σ) ≠ 0 at hn
  have hread {i : Fin 3} (hi : ‖v i‖ ≤ H) : σ 2 = i :=
    channel_input_slot U j H hU v σ hn hi
  have hpass (i : Fin 4) (hi : ‖d i‖ ≤ M) : ‖v (parentSlot i)‖ ≤ H := by
    fin_cases i
    · exact (hlocal X (d 0) (d 1) 0 2 hX).2 hi
    · exact (hlocal X (d 0) (d 1) 1 2 hX).2 hi
    · exact hi.trans hMH
    · exact hi.trans hMH
  have hb : b ≠ 0 := by
    intro hb₀
    have ht₀ : t 0 = k := by rwa [hb₀] at htb
    have ha₀ : ‖a 0‖ ≤ M := (hlocal Y p (t 0-p) 2 0 hY).1 (by
      change ‖p + (t 0 - p)‖ ≤ L
      rwa [hparts, ht₀])
    have ha₁ : ‖a 1‖ ≤ M := (hlocal Y p (t 0-p) 2 1 hY).1 (by
      change ‖p + (t 0 - p)‖ ≤ L
      rwa [hparts, ht₀])
    have hs (i : Fin 4) (hi : ‖a i‖ ≤ M) : σ 2 = parentSlot (τ.symm i) :=
      hread (hpass (τ.symm i) (by simpa only [d, Function.comp_apply, Equiv.apply_symm_apply] using hi))
    have heq := (hs 0 ha₀).symm.trans (hs 1 ha₁)
    have hpair : ∀ i l : Fin 4, i ≠ l → parentSlot i = parentSlot l →
        (i = 0 ∧ l = 1) ∨ (i = 1 ∧ l = 0) := by decide
    have hHead : (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by
      rcases hpair _ _ (τ.symm.injective.ne (by decide)) heq with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact Or.inl ⟨(τ.symm_apply_eq.mp h0).symm, (τ.symm_apply_eq.mp h1).symm⟩
      · exact Or.inr ⟨(τ.symm_apply_eq.mp h1).symm, (τ.symm_apply_eq.mp h0).symm⟩
    obtain ⟨χ, hχ⟩ := channel_return τ hHead
    apply hn
    change U j (fastTreeIncident (fastTreeDaughters t p ∘ τ) ∘ σ) = 0
    rw [hχ]
    exact channel_off_diagonal U j H hU q k (hk.trans (hLM.trans hMH)) hOff
      (σ.trans (χ.trans ρ))
  have hd : d e = k := by
    change a (τ (τ.symm b.succ)) = k
    rw [Equiv.apply_symm_apply]
    change fastTreeDaughters t p b.succ = k
    rw [channel_daughters_tail t p hb, htb]
  have haHard (i : Fin 4) (hi : i ≠ b.succ) (hsmall : ‖a i‖ ≤ M) : False := by
    fin_cases i
    · exact (htHard 0 hb.symm).not_ge (by
        have h := (hlocal Y p (t 0-p) 0 2 hY).2 hsmall
        change ‖p + (t 0 - p)‖ ≤ H at h
        rwa [hparts] at h)
    · exact (htHard 0 hb.symm).not_ge (by
        have h := (hlocal Y p (t 0-p) 1 2 hY).2 hsmall
        change ‖p + (t 0 - p)‖ ≤ H at h
        rwa [hparts] at h)
    · have hi' : (1 : Fin 3) ≠ b := fun he => hi (congrArg Fin.succ he)
      exact (htHard 1 hi').not_ge ((hsmall.trans hMH : ‖t 1‖ ≤ H))
    · have hi' : (2 : Fin 3) ≠ b := fun he => hi (congrArg Fin.succ he)
      exact (htHard 2 hi').not_ge ((hsmall.trans hMH : ‖t 2‖ ≤ H))
  have hτe : τ e = b.succ := τ.apply_symm_apply _
  have he0 : e ≠ 0 := by
    intro he
    have hdk : d 0 = k := he ▸ hd
    have hsmall : ‖d 1‖ ≤ M := (hlocal X (d 0) (d 1) 0 1 hX).1 (by change ‖d 0‖ ≤ L; rwa [hdk])
    exact haHard (τ 1) (fun he' => (by decide : (1 : Fin 4) ≠ 0)
      ((τ.injective (he'.trans hτe.symm)).trans he)) hsmall
  have he1 : e ≠ 1 := by
    intro he
    have hdk : d 1 = k := he ▸ hd
    have hsmall : ‖d 0‖ ≤ M := (hlocal X (d 0) (d 1) 1 0 hX).1 (by change ‖d 1‖ ≤ L; rwa [hdk])
    exact haHard (τ 0) (fun he' => (by decide : (0 : Fin 4) ≠ 1)
      ((τ.injective (he'.trans hτe.symm)).trans he)) hsmall
  refine ⟨hb, he0, he1, hread ?_⟩
  change ‖fastTreeIncident d (parentSlot e)‖ ≤ H
  rw [channel_parent_tail d he0 he1, hd]
  exact hk.trans (hLM.trans hMH)

end QG.Scalar.Scattering
