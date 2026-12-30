import QG.Scalar.Laboratory.Communication.Offers.GateInterval
import QG.Scalar.Laboratory.Controls.Calendar

/-! The complete relay slots of the actual long timetable. -/

noncomputable section

open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {n : ℕ} {W : Wiring ι} {s : Program}

/-- The exceptional long primary timetable completes a quarter of
the relays before its landing. -/
def completedRelayCount (s : Program) (n : ℕ) : ℕ :=
  if s.early = true ∧ s.through = false then n / 4 else n

private abbrev slotStart (a : ℝ × ℝ) := a.1 - a.2/2
private abbrev slotEnd (a : ℝ × ℝ) := a.1 + a.2/2

private theorem long_commands (hLong : s.trial = .long) :
    commands s S n = List.ofFn (fun i : Fin n => slot s S n (i.val+1)) ++
      (delivery s S n :: if s.writer then [gate s S n false, gate s S n true] else []) := by
  simp [commands, includeBlank, schedule, hLong, List.append_assoc]

omit [Fintype ι] in
private theorem long_actions (W : Wiring ι) (hLong : s.trial = .long) :
    ∃ rest, actions W s n =
      List.ofFn (fun i : Fin n => Step.transfer (W.chain i.val) (W.chain (i.val+1))) ++ rest := by
  unfold actions includeBlank program
  simp only [hLong, reduceCtorEq, or_self, ite_false, true_or, ite_true, List.append_assoc]
  exact ⟨_, rfl⟩

omit [Fintype ι] in
private theorem long_action_count (W : Wiring ι) (hLong : s.trial = .long) :
    n ≤ (actions W s n).length := by
  obtain ⟨rest, h⟩ := long_actions (n := n) W hLong
  rw [h, List.length_append, List.length_ofFn]
  omega

/-- Use the index of the transfer in the original action list. -/
def longRelayIndex (W : Wiring ι) (hLong : s.trial = .long) (i : Fin n) :
    Fin (actions W s n).length :=
  ⟨i.val, i.isLt.trans_le (long_action_count W hLong)⟩

omit [Fintype ι] in
theorem longRelayIndex_action (W : Wiring ι) (hLong : s.trial = .long) (i : Fin n) :
    (actions W s n).get (longRelayIndex W hLong i) =
      Step.transfer (W.chain i.val) (W.chain (i.val+1)) := by
  obtain ⟨rest, h⟩ := long_actions (n := n) W hLong
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (longRelayIndex W hLong i).isLt]
  change (actions W s n)[i.val]? = _
  rw [h, List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  simp

variable (C : Canonical.Timing.Circle D S ε y (actions W s n) (commands s S n))

theorem longRelayIndex_command (hLong : s.trial = .long) (i : Fin n) :
    C.slot (longRelayIndex W hLong i) = slot s S n (i.val+1) := by
  apply Option.some.inj
  unfold Circle.slot
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (Fin.cast C.matched.symm (longRelayIndex W hLong i)).isLt]
  change (commands s S n)[i.val]? = _
  rw [long_commands hLong, List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  simp

private theorem long_slot_cases (hLong : s.trial = .long) (j : Fin (actions W s n).length) :
    (∃ i : Fin n, j = longRelayIndex W hLong i) ∨
      C.slot j = delivery s S n ∨ ∃ k, C.slot j = gate s S n k := by
  by_cases hj : j.val < n
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · right
    have hm : (commands s S n)[j.val]? = some (C.slot j) := by
      exact List.getElem?_eq_getElem (Fin.cast C.matched.symm j).isLt
    rw (occs := .pos [1]) [long_commands hLong] at hm
    rw [List.getElem?_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hj)] at hm
    have hmem := List.mem_of_getElem? hm
    rcases List.mem_cons.mp hmem with h | h
    · exact Or.inl h
    · right
      by_cases hw : s.writer = true
      · simp only [hw, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
        exact h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      · simp [hw] at h

private theorem completedRelayCount_bounds (hn : 4 ≤ n) : 1 ≤ completedRelayCount s n ∧ completedRelayCount s n ≤ n := by
  unfold completedRelayCount
  split <;> omega

private theorem relay_windows_order (s : Program) (hS : 0 < S) (hn : 4 ≤ n)
    {r q : ℕ} (hrq : r < q) : slotEnd (slot s S n r) < slotStart (slot s S n q) := by
  have hp := (link_bounds hS hn).1
  have h : (r : ℝ) + 1 ≤ q := by exact_mod_cast (show r+1 ≤ q by omega)
  have hh := mul_le_mul_of_nonneg_right h hp.le
  unfold slot slotStart slotEnd
  split_ifs <;> dsimp <;> linarith

private theorem relays_before_delivery (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {r : ℕ} (hr : r ≤ completedRelayCount s n) :
    slotEnd (slot s S n r) < slotStart (delivery s S n) := by
  by_cases ht : s.through = true
  · exact QG.Scalar.Laboratory.through_before_landing s hS hn
      (hr.trans (completedRelayCount_bounds (s := s) hn).2) hLong ht
  have hf := Bool.eq_false_of_not_eq_true ht
  by_cases he : s.early = true
  · obtain ⟨m, hm⟩ := hd
    have hh : n/4 = m := by omega
    have hr' : r ≤ m := by simpa only [completedRelayCount, he, hf, and_self, ite_true, hh] using hr
    exact (QG.Scalar.Laboratory.delay_early_separation s hS hn hm hLong hf he (r := r)).1 hr'
  · have hp := (link_bounds hS hn).1
    have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr.trans (completedRelayCount_bounds (s := s) hn).2
    have hEq : (n : ℝ) * link S n = S := mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
    have hBound := (mul_le_mul_of_nonneg_right hrn hp.le).trans_eq hEq
    simp only [slotStart, slotEnd, slot, delivery, ScalarModel.Lab.guard, hLong, reduceCtorEq, he, hf,
      Bool.false_eq_true, ite_false]
    linarith

private theorem remaining_relays_after_read (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {r : ℕ} (hr : completedRelayCount s n < r) (hrn : r ≤ n) :
    terminal s S n .second + window S n < slotStart (slot s S n r) := by
  by_cases he : s.early = true ∧ s.through = false
  · obtain ⟨m, hm⟩ := hd
    have hh : n/4 = m := by omega
    have hr' : m < r := by simpa [completedRelayCount, he.1, he.2, hh] using hr
    exact (QG.Scalar.Laboratory.delay_early_separation s hS hn hm hLong he.2 he.1 (r := r)).2 hr'
  · simp only [completedRelayCount, he, ite_false] at hr
    omega

private theorem writes_after_delivery (s : Program) (hS : 0 < S) (hn : 4 ≤ n) (k : Bool) :
    slotEnd (delivery s S n) ≤ slotStart (gate s S n k) := by
  have hp := (link_bounds hS hn).1
  cases k <;> simp [slotStart, slotEnd, delivery, gate, cell] <;> linarith

private theorem delivery_before_read (s : Program) (hS : 0 < S) (hn : 4 ≤ n) :
    slotEnd (delivery s S n) ≤ terminal s S n .second + window S n := by
  have hp := (link_bounds hS hn).1
  simp [slotEnd, delivery, terminal, window, cell]
  linarith

private theorem opening_before_first (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) {t : ℝ} (hOpen : |t - offer s S n| ≤ 0.01 * cell S n) :
    -S ≤ t ∧ t ≤ slotStart (slot s S n 1) := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hl, hu⟩ := abs_le.mp hOpen
  simp only [offer, hLong, sub_zero, cell] at hl hu
  refine ⟨by linarith, ?_⟩
  unfold slot slotStart
  split_ifs <;> dsimp <;> linarith

private theorem faces_active (hS : 0 < S) {p : ℝ × ℝ} (hp : QG.Scalar.Laboratory.InteriorSlot S p) :
    slotStart p / S ∈ Icc (-1 : ℝ) 4 ∧ slotEnd p / S ∈ Icc (-1 : ℝ) 4 := by
  have hm : slotStart p ≤ slotEnd p := by dsimp [slotStart, slotEnd]; linarith [hp.1]
  have hL : -1 ≤ slotStart p / S := (le_div_iff₀ hS).mpr (by
    dsimp [slotStart]; linarith [hp.2.1])
  have hR : slotEnd p / S ≤ 4 := (div_le_iff₀ hS).mpr hp.2.2.le
  have h := div_le_div_of_nonneg_right hm hS.le
  exact ⟨⟨hL, h.trans hR⟩, ⟨hL.trans h, hR⟩⟩

private theorem start_le_end {p : ℝ × ℝ} (hp : 0 ≤ p.2) : slotStart p ≤ slotEnd p := by
  dsimp [slotStart, slotEnd]
  linarith

/-- Physical cuts at the opening and at the right faces of the original relay slots. -/
def longRelayCut (s : Program) (S : ℝ) (n : ℕ) (opening : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then opening else slotEnd (slot s S n r)

/-- From the actual opening, each completed slot applies its certified transfer
to the entering column of the same differentiated gate path. Between the last
completed relay and landing all rates vanish. -/
theorem gatePart_longRelayPrefix (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Fin n → Unitary x.H x.H,
      (∀ i, Canonical.Timing.does D (V i) (Step.transfer (W.chain i.val) (W.chain (i.val+1)))) ∧
      (∀ i, i.val < completedRelayCount s n → ∀ z,
        G (longRelayCut s S n opening (i.val+1) / S) z =
          V i (G (longRelayCut s S n opening i.val / S) z)) ∧
      (∀ z, G (slotStart (delivery s S n) / S) z =
        G (longRelayCut s S n opening (completedRelayCount s n) / S) z) := by
  have hSlot (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :=
    QG.Scalar.Laboratory.relay_interior s hS hn hr hrn
  obtain ⟨hOpenLo, hOpenHi⟩ := opening_before_first hLong hS hn hOpen
  have hCut (i : Fin n) : longRelayCut s S n opening i.val ≤ slotStart (slot s S n (i.val+1)) := by
    by_cases hi : i.val = 0
    · simpa [longRelayCut, hi] using hOpenHi
    · simpa [longRelayCut, hi] using (relay_windows_order s hS hn (Nat.lt_succ_self i.val)).le
  have hCutActive (i : Fin n) : longRelayCut s S n opening i.val / S ∈ Icc (-1 : ℝ) 4 := by
    by_cases hi : i.val = 0
    · rw [longRelayCut, ite_eq_left hi]
      exact ⟨(le_div_iff₀ hS).mpr (by simpa using hOpenLo),
        (div_le_div_of_nonneg_right hOpenHi hS.le).trans
          (faces_active hS (hSlot 1 le_rfl (by omega))).1.2⟩
    · rw [longRelayCut, ite_eq_right hi]
      exact (faces_active hS (hSlot i.val (by omega) i.isLt.le)).2
  have hFull (i : Fin n) (hi : i.val < completedRelayCount s n) :
      ∃ U : Unitary x.H x.H,
        Canonical.Timing.does D U ((actions W s n).get (longRelayIndex W hLong i)) ∧
        NormedSpace.exp ((-Complex.I) • C.K (longRelayIndex W hLong i)) = unitaryOp U ∧
        ∀ z, G (slotEnd (slot s S n (i.val+1)) / S) z =
          U (G (longRelayCut s S n opening i.val / S) z) := by
    have hI := hSlot (i.val+1) (by omega) i.isLt
    have hEnd := start_le_end hI.1.le
    refine gatePart_fullSlot C hG hS (longRelayIndex W hLong i) (hCutActive i)
      (faces_active hS hI).2 (div_le_div_of_nonneg_right ((hCut i).trans hEnd) hS.le)
      ?_ ?_ ?_
    · rw [longRelayIndex_command C hLong, mul_div_cancel₀ _ hS.ne']
      exact hCut i
    · rw [longRelayIndex_command C hLong, mul_div_cancel₀ _ hS.ne']
    · intro t ht j hj
      have hLo : longRelayCut s S n opening i.val ≤ S*t := by
        simpa [mul_comm S t] using (div_le_iff₀ hS).mp ht.1
      have hHi : S*t ≤ slotEnd (slot s S n (i.val+1)) := by
        simpa [mul_comm S t] using (le_div_iff₀ hS).mp ht.2
      apply circle_rate_zero
      rcases long_slot_cases C hLong j with ⟨k, rfl⟩ | hDel | ⟨k, hWrite⟩
      · rw [longRelayIndex_command C hLong]
        have hne : k.val ≠ i.val := fun h => hj (congrArg (longRelayIndex W hLong) (Fin.ext h))
        rcases lt_or_gt_of_ne hne with hki | hik
        · right
          have hne₀ : i.val ≠ 0 := by omega
          rw [longRelayCut, ite_eq_right hne₀] at hLo
          by_cases he : k.val+1 = i.val
          · exact he ▸ hLo
          · exact ((relay_windows_order s hS hn (show k.val+1 < i.val by omega)).le.trans
              (start_le_end (hSlot i.val (by omega) i.isLt.le).1.le)).trans hLo
        · exact Or.inl (hHi.trans (relay_windows_order s hS hn (Nat.succ_lt_succ hik)).le)
      · rw [hDel]
        exact Or.inl (hHi.trans (relays_before_delivery hLong hS hn hd (Nat.succ_le_of_lt hi)).le)
      · rw [hWrite]
        exact Or.inl (hHi.trans ((relays_before_delivery hLong hS hn hd (Nat.succ_le_of_lt hi)).le.trans
          ((start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le).trans (writes_after_delivery s hS hn k))))
  have hGate (i : Fin n) :
      ∃ U : Unitary x.H x.H,
        Canonical.Timing.does D U (Step.transfer (W.chain i.val) (W.chain (i.val+1))) ∧
        ∀ _ : i.val < completedRelayCount s n, ∀ z,
          G (longRelayCut s S n opening (i.val+1) / S) z =
            U (G (longRelayCut s S n opening i.val / S) z) := by
    by_cases hi : i.val < completedRelayCount s n
    · obtain ⟨U, hU, _, hEq⟩ := hFull i hi
      rw [longRelayIndex_action W hLong] at hU
      exact ⟨U, hU, fun _ z => by simpa [longRelayCut, Nat.succ_ne_zero] using hEq z⟩
    · obtain ⟨_, _, U, hU, _, _⟩ := C.gates (longRelayIndex W hLong i)
      rw [longRelayIndex_action W hLong] at hU
      exact ⟨U, hU, fun hi' => (hi hi').elim⟩
  choose V hV hNext using hGate
  refine ⟨V, hV, hNext, fun z => ?_⟩
  obtain ⟨hPos, hLe⟩ := completedRelayCount_bounds (s := s) hn
  have hDel := relays_before_delivery hLong hS hn hd le_rfl
  rw [longRelayCut, ite_eq_right (by omega)]
  refine gatePart_quiet C hG (div_le_div_of_nonneg_right hDel.le hS.le) ?_ z
  intro t ht j
  have hLo : slotEnd (slot s S n (completedRelayCount s n)) ≤ S*t := by
    simpa [mul_comm S t] using (div_le_iff₀ hS).mp ht.1
  have hHi : S*t ≤ slotStart (delivery s S n) := by
    simpa [mul_comm S t] using (le_div_iff₀ hS).mp ht.2
  apply circle_rate_zero
  rcases long_slot_cases C hLong j with ⟨i, rfl⟩ | hDelivery | ⟨k, hWrite⟩
  · rw [longRelayIndex_command C hLong]
    rcases lt_trichotomy (i.val+1) (completedRelayCount s n) with h | h | h
    · exact Or.inr (((relay_windows_order s hS hn h).le.trans
        (start_le_end (hSlot _ hPos hLe).1.le)).trans hLo)
    · exact Or.inr (h ▸ hLo)
    · exact Or.inl (hHi.trans
        ((((start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le).trans
          (delivery_before_read s hS hn))).trans (remaining_relays_after_read hLong hS hn hd h i.isLt).le))
  · rw [hDelivery]
    exact Or.inl hHi
  · rw [hWrite]
    exact Or.inl (hHi.trans ((start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le).trans
      (writes_after_delivery s hS hn k)))

/-- Every delayed relay beyond the completed prefix has zero activation at
all physical times through the entire nominal second-read window. -/
theorem longRelay_rate_zero_through_read (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    (i : Fin n) (hi : completedRelayCount s n ≤ i.val) {t : ℝ}
    (ht : S*t ≤ terminal s S n .second + window S n) :
    C.rate (longRelayIndex W hLong i) t = 0 := by
  apply circle_rate_zero
  rw [longRelayIndex_command C hLong]
  exact Or.inl (ht.trans (remaining_relays_after_read hLong hS hn hd (Nat.lt_succ_of_le hi) i.isLt).le)

end QG.Scalar.Measurements.Laboratory
