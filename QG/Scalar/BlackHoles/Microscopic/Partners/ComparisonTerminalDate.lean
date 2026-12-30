import QG.Scalar.BlackHoles.Microscopic.Partners.ComparisonVacuumHistory

/-! The positive-to-ground visit in each nonzero finite history is the
unique terminal emission. The original visit index fixes its Fock slot. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical

namespace QG.Scalar.Microscopic.ComparisonVacuum

open private boundary_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {M : ℕ}

/-- Read the body row before visit `k`, or the last row beyond the horizon. -/
def state (a : Row d M) : {n : ℕ} → Path d M n → ℕ → Row d M
  | 0, _, _ => a
  | n + 1, p, k => if n < k then p.2.1 else state a p.1 k

@[simp] theorem state_zero (a : Row d M) {n : ℕ} (p : Path d M n) : state a p 0 = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨p,e⟩
    simp [state,ih]

@[simp] theorem state_last (a : Row d M) {n : ℕ} (p : Path d M n) :
    state a p n = lastRow a p := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases p with ⟨p,e⟩
    simp [state,lastRow]

variable (G : StationaryContactData d) (A : Allocation d) (E : ExteriorFallbackMargins d)

private theorem read_step (a : Row d M) {n : ℕ} (p : Path d M n)
    (hp : amplitude (F := F) G A E a p ≠ 0) {k : ℕ} (hk : k < n) :
    ∃ e : Edge d M, e.1 = state a p (k + 1) ∧ word e = words p k ∧
      coefficient (F := F) G A E (state a p k) e ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases p with ⟨p,e⟩
    change amplitude (F := F) G A E a p * coefficient (F := F) G A E (lastRow a p) e ≠ 0 at hp
    obtain ⟨hp,he⟩ := mul_ne_zero_iff.mp hp
    by_cases hj : k = n
    · subst k
      exact ⟨e, by simp [state], (words_append p e).symm, by simpa [state] using he⟩
    · have hlt : k < n := by omega
      obtain ⟨q,hq,hw,hc⟩ := ih p hp hlt
      refine ⟨q,?_,hw.trans (words_append_of_lt p e hlt).symm,?_⟩
      · simpa [state, show ¬n < k + 1 by omega] using hq
      · simpa [state, show ¬n < k by omega] using hc

private theorem monotone_descent (a : Row d M) {n : ℕ} (p : Path d M n)
    (hp : amplitude (F := F) G A E a p ≠ 0) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    level (state a p j) ≤ level (state a p i) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hj' : i = j + 1
    · subst i
      exact le_rfl
    · obtain ⟨e,he,_,hc⟩ := read_step G A E a p hp (show j < n by omega)
      have hd := debit G A E (state a p j) e hc
      rw [he] at hd
      exact (show level (state a p (j + 1)) ≤ level (state a p j) by omega).trans
        (ih (by omega) (by omega))

/-- Every nonzero extracted path from a positive opening row has one
positive-to-zero visit. Its exact terminal word is in slot `-k`, with
`k` the index given here. -/
theorem terminal_date (a : Row d M) {n : ℕ} (p : Path d M n)
    (hp : amplitude (F := F) G A E a p ≠ 0) (ha : 0 < level a)
    (hz : level (lastRow a p) = 0) :
    ∃! k, k < n ∧ boundary d (level (state a p k)) ∧
      level (state a p (k + 1)) = 0 ∧ terminal d (level (state a p k)) (words p k).val := by
  let h : ∃ k, level (state a p k) = 0 := ⟨n,by simpa using hz⟩
  let j := Nat.find h
  have hj : level (state a p j) = 0 := Nat.find_spec h
  have hjn : j ≤ n := Nat.find_min' h (by simpa using hz)
  have hj0 : 0 < j := by
    by_contra! h'
    have hzero : j = 0 := by omega
    rw [hzero,state_zero] at hj
    omega
  let k := j - 1
  have hk' : k + 1 = j := by dsimp [k]; omega
  have hk : k < n := by omega
  have hkpos : 0 < level (state a p k) :=
    Nat.pos_of_ne_zero (Nat.find_min h (by change k < j; omega))
  obtain ⟨e,he,hw,hc⟩ := read_step G A E a p hp hk
  have he0 : level e.1 = 0 := by rw [he,hk',hj]
  have ht := terminal_of_ground G A E (state a p k) e hc hkpos he0
  refine ⟨k,⟨hk,ht.1,by simpa only [hk'] using hj,hw ▸ ht.2⟩,?_⟩
  rintro l ⟨hl,hb,hl0,_⟩
  have hp' := Nat.find_min' h hl0
  change j ≤ l + 1 at hp'
  have hjl : l < j := by
    by_contra! hle
    have hd := monotone_descent G A E a p hp hle hl.le
    rw [hj] at hd
    have hbpos : 0 < level (state a p l) := boundary_pos G hb
    omega
  omega

/-- Zero waits remain present in the record. At a terminal source,
every other visit has the vacuum word, and a finished body emits no
later word. -/
theorem other_words_vacuum (a : Row d M) {n : ℕ} (p : Path d M n)
    (hp : amplitude (F := F) G A E a p ≠ 0)
    {k l : ℕ} (hk : k < n) (hkpos : 0 < level (state a p k))
    (hk0 : level (state a p (k + 1)) = 0) (hl : l < n)
    (h : k < l ∨ l < k ∧ boundary d (level (state a p l))) :
    words p l = visitVacuumWord := by
  obtain ⟨e,he,hw,hc⟩ := read_step G A E a p hp hl
  rw [← hw]
  rcases h with hlt | ⟨hlt,hb⟩
  · have hh := monotone_descent G A E a p hp (show k + 1 ≤ l by omega) hl.le
    rw [hk0] at hh
    exact ground_word G A E (state a p l) e hc (Nat.eq_zero_of_le_zero hh)
  · by_contra hne
    have hzero := ground_of_terminal_word G A E (state a p l) e hc hb hne
    rw [he] at hzero
    have hh := monotone_descent G A E a p hp (show l + 1 ≤ k by omega) hk.le
    omega

end QG.Scalar.Microscopic.ComparisonVacuum
