import QG.ScalarModel.LabGates

/-! A token-controlled toggle on ordinary laboratory rows. -/

noncomputable section

namespace QG.Canonical.Timing
open QG.ScalarModel
open scoped Classical

variable {ι : Type} {I J : Lab.Row ι} {a b : ι → ℕ} {k : Fin 4}

def token (I : Lab.Row ι) (a : ι → ℕ) : Option (Fin 4) :=
  if Lab.ready I a then none else
    if h : ∃ k, Lab.tokenAt I a k then some h.choose else some 3

private theorem tokenAt_not_ready (hk : Lab.tokenAt I a k) : ¬ Lab.ready I a := by
  intro hr
  have h : a (I k) = 1 := by simpa using hk k
  exact Nat.zero_ne_one ((hr k).symm.trans h)

private theorem tokenAt_unique {l : Fin 4} (hk : Lab.tokenAt I a k) (hl : Lab.tokenAt I a l) :
    k = l := by
  by_contra hkl
  have h₁ : a (I k) = 1 := by simpa using hk k
  have h₀ : a (I k) = 0 := by simpa only [ite_eq_right hkl] using hl k
  exact Nat.one_ne_zero (h₁.symm.trans h₀)

theorem token_of_ready (hr : Lab.ready I a) : token I a = none := by
  rw [token, ite_eq_left hr]

theorem token_of_tokenAt (hk : Lab.tokenAt I a k) : token I a = some k := by
  have h : ∃ l, Lab.tokenAt I a l := ⟨k, hk⟩
  rw [token, ite_eq_right (tokenAt_not_ready hk), dite_eq_left h]
  exact congrArg some (tokenAt_unique h.choose_spec hk)

theorem token_of_complement (hr : ¬ Lab.ready I a) (hk : ¬ ∃ k, Lab.tokenAt I a k) :
    token I a = some 3 := by
  rw [token, ite_eq_right hr, dite_eq_right hk]

private theorem token_congr (h : ∀ i, a (I i) = b (I i)) : token I a = token I b := by
  have hr : Lab.ready I a ↔ Lab.ready I b := by simp only [Lab.ready, h]
  have ht (l : Fin 4) : Lab.tokenAt I a l ↔ Lab.tokenAt I b l := by
    simp only [Lab.tokenAt, h]
  by_cases ha : Lab.ready I a
  · rw [token_of_ready ha, token_of_ready (hr.mp ha)]
  · by_cases hex : ∃ l, Lab.tokenAt I a l
    · obtain ⟨l, hl⟩ := hex
      rw [token_of_tokenAt hl, token_of_tokenAt ((ht l).mp hl)]
    · have hb : ¬ Lab.ready I b := fun h => ha (hr.mpr h)
      have hbad : ¬ ∃ l, Lab.tokenAt I b l := fun ⟨l, hl⟩ => hex ⟨l, (ht l).mpr hl⟩
      rw [token_of_complement ha hex, token_of_complement hb hbad]

def propagate (I J : Lab.Row ι) (a : ι → ℕ) : ι → ℕ :=
  match token I a with
  | none => a
  | some k => Lab.toggle J k a

private theorem toggle_ready_to_token (hJ : Function.Injective J) (ha : Lab.ready J a) :
    Lab.tokenAt J (Lab.toggle J k a) k := by
  intro i
  rw [Lab.toggle, ite_eq_left ha]
  by_cases hi : i = k
  · subst i
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne (fun h => hi (hJ h)), ite_eq_right hi, ha i]

private theorem toggle_token_to_ready (hJ : Function.Injective J) (hk : Lab.tokenAt J a k) :
    Lab.ready J (Lab.toggle J k a) := by
  intro i
  rw [Lab.toggle, ite_eq_right (tokenAt_not_ready hk), ite_eq_left hk]
  by_cases hi : i = k
  · subst i
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne (fun h => hi (hJ h))]
    simpa only [ite_eq_right hi] using hk i

private theorem toggle_involutive (hJ : Function.Injective J) :
    Function.Involutive (Lab.toggle J k) := by
  intro a
  by_cases ha : Lab.ready J a
  · have ht := toggle_ready_to_token (k := k) hJ ha
    have hstep : Lab.toggle J k a = Function.update a (J k) 1 := ite_eq_left ha
    rw [Lab.toggle, ite_eq_right (tokenAt_not_ready ht), ite_eq_left ht, hstep,
      Function.update_idem, ← ha k, Function.update_eq_self]
  · by_cases hk : Lab.tokenAt J a k
    · have hr := toggle_token_to_ready hJ hk
      have hstep : Lab.toggle J k a = Function.update a (J k) 0 := by
        rw [Lab.toggle, ite_eq_right ha, ite_eq_left hk]
      have hak : a (J k) = 1 := by simpa using hk k
      rw [Lab.toggle, ite_eq_left hr, hstep, Function.update_idem, ← hak, Function.update_eq_self]
    · have hstep : Lab.toggle J k a = a := by
        rw [Lab.toggle, ite_eq_right ha, ite_eq_right hk]
      rw [hstep, hstep]

theorem propagate_spectator (I : Lab.Row ι) {x : ι} (hx : x ∉ Set.range J) :
    propagate I J a x = a x := by
  cases ht : token I a with
  | none => rw [propagate, ht]
  | some l =>
    have hne : x ≠ J l := fun h => hx ⟨l, h.symm⟩
    simp only [propagate, ht, Lab.toggle, ite_apply, Function.update_of_ne hne, ite_self]

theorem propagate_input (hIJ : Disjoint (Set.range I) (Set.range J)) (a : ι → ℕ) (i : Fin 4) :
    propagate I J a (I i) = a (I i) :=
  propagate_spectator I (Set.disjoint_left.mp hIJ ⟨i, rfl⟩)

theorem propagate_involutive (hJ : Function.Injective J)
    (hIJ : Disjoint (Set.range I) (Set.range J)) : Function.Involutive (propagate I J) := by
  intro a
  have ht : token I (propagate I J a) = token I a := token_congr (propagate_input hIJ a)
  cases ha : token I a with
  | none => simp only [propagate, ha]
  | some k =>
    have hstep : propagate I J a = Lab.toggle J k a := by simp only [propagate, ha]
    calc
      propagate I J (propagate I J a) = Lab.toggle J k (propagate I J a) := by
        rw [propagate, ht, ha]
      _ = a := by rw [hstep, toggle_involutive hJ]

theorem propagate_into_ready (hJ : Function.Injective J) (ha : Lab.ready J a)
    (hk : token I a = some k) : Lab.tokenAt J (propagate I J a) k := by
  rw [propagate, hk]
  exact toggle_ready_to_token hJ ha

theorem propagate_of_ready (hr : Lab.ready I a) : propagate I J a = a := by
  rw [propagate, token_of_ready hr]

theorem propagate_target_token (hJ : Function.Injective J) (ha : Lab.ready J a) :
    token J (propagate I J a) = token I a := by
  cases ht : token I a with
  | none =>
    have hstep : propagate I J a = a := by rw [propagate, ht]
    rw [hstep, token_of_ready ha]
  | some k => exact token_of_tokenAt (propagate_into_ready hJ ha ht)

theorem propagate_failure (hJ : Function.Injective J) (ha : Lab.ready J a)
    (hr : ¬ Lab.ready I a) (hk : ¬ ∃ k, Lab.tokenAt I a k) :
    Lab.tokenAt J (propagate I J a) 3 :=
  propagate_into_ready hJ ha (token_of_complement hr hk)

theorem propagate_of_inactive_target (hk : token I a = some k) (hr : ¬ Lab.ready J a)
    (ht : ¬ Lab.tokenAt J a k) : propagate I J a = a := by
  simp only [propagate, hk, Lab.toggle, ite_eq_right hr, ite_eq_right ht]

theorem propagate_disabled (enabled : Bool) (h : enabled = false) :
    (if enabled then propagate I J a else a) = a := by
  simp [h]

end QG.Canonical.Timing
