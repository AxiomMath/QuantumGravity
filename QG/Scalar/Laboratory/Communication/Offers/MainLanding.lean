import QG.Scalar.Laboratory.Communication.Offers.RelayIntervals

/-! Original main-schedule indices, relay quiet intervals and landing. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds guard_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private slotStart slotEnd relay_windows_order relays_before_delivery
  remaining_relays_after_read faces_active start_le_end completedRelayCount_bounds
  writes_after_delivery opening_before_first from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {n : ℕ} {W : Wiring ι} {s : Program}

/-- The transverse command occurs only in the writer trial. -/
def mainWriterHop (s : Program) (S : ℝ) (n : ℕ) : ℝ × ℝ :=
  (ScalarModel.Lab.guard s S - link S n, link S n / 4)

/-- The literal first and second writer actions in the installed wiring. -/
def mainWriteStep (W : Wiring ι) (s : Program) (again : Bool) : Step ι :=
  if s.coherent then
    if again then .transfer (W.port s .first) (W.port s .second)
    else .transfer (W.port s .entry) (W.port s .first)
  else if again then .copy (W.memories s) else .detect s.basis (W.port s .entry) (W.memories s)

private def preSize (s : Program) (n : ℕ) : ℕ :=
  match s.trial with
  | .long => n
  | .writer => 1
  | _ => 0

private def preCommands (s : Program) (S : ℝ) (n : ℕ) : List (ℝ × ℝ) :=
  match s.trial with
  | .long => List.ofFn (fun i : Fin n => slot s S n (i.val+1))
  | .writer => [mainWriterHop s S n]
  | _ => []

private def preActions (W : Wiring ι) (s : Program) (n : ℕ) : List (Step ι) :=
  match s.trial with
  | .long => List.ofFn (fun i : Fin n => Step.transfer (W.chain i.val) (W.chain (i.val+1)))
  | .writer => [.transfer (W.origin s) (W.stage s)]
  | _ => []

private theorem preCommands_length : (preCommands s S n).length = preSize s n := by
  cases h : s.trial <;> simp [preCommands, preSize, h]

omit [Fintype ι] in
private theorem preActions_length : (preActions W s n).length = preSize s n := by
  cases h : s.trial <;> simp [preActions, preSize, h]

private theorem main_commands_eq :
    commands s S n = preCommands s S n ++
      (delivery s S n :: if s.writer then [gate s S n false, gate s S n true] else []) := by
  cases h : s.trial <;>
    simp [commands, includeBlank, schedule, preCommands, mainWriterHop, h, List.append_assoc]

omit [Fintype ι] in
private theorem main_actions_eq :
    actions W s n = preActions W s n ++
      (.transfer (W.stage s) (W.port s .entry) ::
        if s.writer then [mainWriteStep W s false, mainWriteStep W s true] else []) := by
  cases h : s.trial <;> cases hw : s.writer <;> cases hc : s.coherent <;>
    simp [actions, includeBlank, program, preActions, h, hw, hc, mainWriteStep, List.append_assoc]

omit [Fintype ι] in
private theorem preSize_lt : preSize s n < (actions W s n).length := by
  rw [main_actions_eq, List.length_append, preActions_length, List.length_cons]
  omega

/-- Index of the stage-to-entry exchange. In direct trials it is the added blank transfer. -/
def mainLandingIndex (W : Wiring ι) (s : Program) (n : ℕ) : Fin (actions W s n).length :=
  ⟨preSize s n, preSize_lt⟩

/-- The writer trial's origin-to-stage exchange. -/
def mainWriterHopIndex (W : Wiring ι) (h : s.trial = .writer) : Fin (actions W s n).length :=
  ⟨0, Nat.zero_lt_one.trans (by simpa [preSize, h] using
    (preSize_lt (W := W) (s := s) (n := n)))⟩

/-- Indices in the original command list, provided the writer is enabled. -/
def mainWriteIndex (W : Wiring ι) (hw : s.writer = true) (again : Bool) : Fin (actions W s n).length :=
  ⟨preSize s n + (if again then 2 else 1), by
    rw [main_actions_eq, List.length_append, preActions_length, hw]
    cases again <;> simp⟩

omit [Fintype ι] in
theorem mainLandingIndex_action :
    (actions W s n).get (mainLandingIndex W s n) = .transfer (W.stage s) (W.port s .entry) := by
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (mainLandingIndex W s n).isLt]
  change (actions W s n)[preSize s n]? = _
  rw [main_actions_eq, List.getElem?_append_right (by simp [preActions_length]), preActions_length, Nat.sub_self]
  rfl

omit [Fintype ι] in
theorem mainWriterHopIndex_action (h : s.trial = .writer) :
    (actions W s n).get (mainWriterHopIndex W h) = .transfer (W.origin s) (W.stage s) := by
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (mainWriterHopIndex W h).isLt]
  change (actions W s n)[0]? = _
  rw [main_actions_eq]
  simp [preActions, h]

omit [Fintype ι] in
theorem mainWriteIndex_action (hw : s.writer = true) (k : Bool) :
    (actions W s n).get (mainWriteIndex W hw k) = mainWriteStep W s k := by
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (mainWriteIndex W hw k).isLt]
  change (actions W s n)[preSize s n + (if k then 2 else 1)]? = _
  rw [main_actions_eq, List.getElem?_append_right (by simp [preActions_length]), preActions_length]
  cases k <;> simp [hw]

variable (C : Canonical.Timing.Circle D S ε y (actions W s n) (commands s S n))

theorem mainLandingIndex_command : C.slot (mainLandingIndex W s n) = delivery s S n := by
  apply Option.some.inj
  unfold Circle.slot
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (Fin.cast C.matched.symm (mainLandingIndex W s n)).isLt]
  change (commands s S n)[preSize s n]? = _
  rw [main_commands_eq, List.getElem?_append_right (by simp [preCommands_length]), preCommands_length, Nat.sub_self]
  rfl

theorem mainWriterHopIndex_command (h : s.trial = .writer) :
    C.slot (mainWriterHopIndex W h) = mainWriterHop s S n := by
  apply Option.some.inj
  unfold Circle.slot
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (Fin.cast C.matched.symm (mainWriterHopIndex W h)).isLt]
  change (commands s S n)[0]? = _
  rw [main_commands_eq]
  simp [preCommands, h]

theorem mainWriteIndex_command (hw : s.writer = true) (k : Bool) :
    C.slot (mainWriteIndex W hw k) = gate s S n k := by
  apply Option.some.inj
  unfold Circle.slot
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem (Fin.cast C.matched.symm (mainWriteIndex W hw k)).isLt]
  change (commands s S n)[preSize s n + (if k then 2 else 1)]? = _
  rw [main_commands_eq, List.getElem?_append_right (by simp [preCommands_length]), preCommands_length]
  cases k <;> simp [hw]

omit [Fintype ι] in
/-- Every command is identified at its actual index, including the blank staging. -/
theorem main_slot_index_cases (j : Fin (actions W s n).length) :
    (∃ h : s.trial = .long, ∃ i : Fin n, j = longRelayIndex W h i) ∨
    (∃ h : s.trial = .writer, j = mainWriterHopIndex W h) ∨
    j = mainLandingIndex W s n ∨
    (∃ hw : s.writer = true, ∃ k, j = mainWriteIndex W hw k) := by
  by_cases hj : j.val < preSize s n
  · by_cases h : s.trial = .long
    · have hi : j.val < n := by simpa [preSize, h] using hj
      exact Or.inl ⟨h, ⟨j.val, hi⟩, Fin.ext rfl⟩
    · by_cases hw : s.trial = .writer
      · have hz : j.val = 0 := by simpa [preSize, hw] using hj
        exact Or.inr (Or.inl ⟨hw, Fin.ext hz⟩)
      · have hzero : preSize s n = 0 := by cases ht : s.trial <;> simp_all [preSize]
        omega
  · right; right
    by_cases he : j.val = preSize s n
    · exact Or.inl (Fin.ext he)
    · right
      have hlen_eq : (actions W s n).length = preSize s n +
          (Step.transfer (W.stage s) (W.port s .entry) ::
            if s.writer then [mainWriteStep W s false, mainWriteStep W s true] else []).length := by
        rw [main_actions_eq, List.length_append, preActions_length]
      have hlen := j.isLt.trans_eq hlen_eq
      by_cases hw : s.writer = true
      · simp [hw] at hlen
        have hq : j.val = preSize s n + 1 ∨ j.val = preSize s n + 2 := by omega
        rcases hq with h | h
        · exact ⟨hw, false, Fin.ext h⟩
        · exact ⟨hw, true, Fin.ext h⟩
      · simp [hw] at hlen
        omega

/-- Evaluate on a physical segment with no active command on its closed interval. -/
theorem gatePart_quiet_dates {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (hS : 0 < S) {a b : ℝ} (hab : a ≤ b)
    (hQuiet : ∀ i, b ≤ slotStart (C.slot i) ∨ slotEnd (C.slot i) ≤ a) (z : x.H.E) :
    G (b/S) z = G (a/S) z := by
  apply gatePart_quiet C hG (div_le_div_of_nonneg_right hab hS.le) _ z
  intro t ht i
  apply circle_rate_zero
  rcases hQuiet i with h | h
  · exact Or.inl ((by simpa only [mul_comm S t] using (le_div_iff₀ hS).mp ht.2 : S*t ≤ b).trans h)
  · exact Or.inr (h.trans (by simpa only [mul_comm S t] using (div_le_iff₀ hS).mp ht.1 : a ≤ S*t))

/-- Apply the original action when its complete slot is isolated inside a physical segment. -/
theorem gatePart_isolated_dates {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (hS : 0 < S) (i : Fin (actions W s n).length) {a b : ℝ}
    (ha : a/S ∈ Icc (-1 : ℝ) 4) (hb : b/S ∈ Icc (-1 : ℝ) 4)
    (hab : a ≤ b) (hBefore : a ≤ slotStart (C.slot i)) (hAfter : slotEnd (C.slot i) ≤ b)
    (hQuiet : ∀ j ≠ i, b ≤ slotStart (C.slot j) ∨ slotEnd (C.slot j) ≤ a) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V ((actions W s n).get i) ∧
      NormedSpace.exp ((-Complex.I) • C.K i) = unitaryOp V ∧
      ∀ z, G (b/S) z = V (G (a/S) z) := by
  have hZero (t : ℝ) (ht : t ∈ Icc (a/S) (b/S)) (j : Fin (actions W s n).length) (hj : j ≠ i) :
      C.rate j t = 0 := by
    apply circle_rate_zero
    rcases hQuiet j hj with h | h
    · exact Or.inl ((by simpa only [mul_comm S t] using (le_div_iff₀ hS).mp ht.2 : S*t ≤ b).trans h)
    · exact Or.inr (h.trans (by simpa only [mul_comm S t] using (div_le_iff₀ hS).mp ht.1 : a ≤ S*t))
  obtain ⟨V, hV, hExp, hEq⟩ := gatePart_fullSlot C hG hS i ha hb
    (div_le_div_of_nonneg_right hab hS.le) (by simpa [mul_div_cancel₀ _ hS.ne'] using hBefore)
    (by simpa [mul_div_cancel₀ _ hS.ne'] using hAfter) hZero
  exact ⟨V, hV, hExp, hEq⟩

private theorem writerHop_before_landing (s : Program) (hS : 0 < S) (hn : 4 ≤ n) :
    slotEnd (mainWriterHop s S n) ≤ slotStart (delivery s S n) := by
  have hp := (link_bounds hS hn).1
  dsimp [slotStart, slotEnd, mainWriterHop, delivery]
  linarith

private theorem landing_window_order (s : Program) (hS : 0 < S) (hn : 4 ≤ n) :
    slotEnd (delivery s S n) ≤ terminal s S n .entry - window S n ∧
      terminal s S n .entry - window S n ≤ terminal s S n .second + window S n := by
  have hp := (link_bounds hS hn).1
  dsimp [slotEnd, delivery, terminal, window, cell]
  constructor <;> linarith

private theorem slotStart_mono_index (s : Program) (hS : 0 < S) (hn : 4 ≤ n)
    {r q : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q) (hqn : q ≤ n) :
    slotStart (slot s S n r) ≤ slotStart (slot s S n q) := by
  rcases eq_or_lt_of_le hrq with rfl | h
  · exact le_rfl
  · exact (start_le_end (QG.Scalar.Laboratory.relay_interior s hS hn hr (hrq.trans hqn)).1.le).trans
      (relay_windows_order s hS hn h).le

/-- The quiet segment following a relay cut ends at the next completed relay
or at landing, whichever comes first. The last early delayed cut therefore
stops at landing, even though the next relay is beyond the second read. -/
theorem gatePart_longRelayQuiet (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {opening a : ℝ} {r : ℕ} (hr : r ≤ completedRelayCount s n)
    (hLo : longRelayCut s S n opening r ≤ a)
    (hHi : a ≤ min
      (if r < completedRelayCount s n then slotStart (slot s S n (r+1))
       else slotStart (delivery s S n))
      (terminal s S n .second + window S n))
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (z : x.H.E) :
    G (a/S) z = G (longRelayCut s S n opening r / S) z := by
  obtain ⟨_, hCount⟩ := completedRelayCount_bounds (s := s) hn
  have hDel : a ≤ slotStart (delivery s S n) := by
    have h := hHi.trans (min_le_left ..)
    by_cases hr' : r < completedRelayCount s n
    · rw [ite_eq_left hr'] at h
      have hm := QG.Scalar.Laboratory.relay_interior s hS hn (by omega : 1 ≤ r+1) ((Nat.succ_le_of_lt hr').trans hCount)
      exact h.trans ((start_le_end hm.1.le).trans
        (relays_before_delivery hLong hS hn hd (Nat.succ_le_of_lt hr')).le)
    · simpa [hr'] using h
  apply gatePart_quiet_dates C hG hS hLo _ z
  intro j
  rcases main_slot_index_cases j with ⟨h, i, rfl⟩ | ⟨h, _⟩ | rfl | ⟨hw, k, rfl⟩
  · rw [longRelayIndex_command C h]
    rcases le_or_gt (i.val+1) r with hPrev | hNext
    · right
      rw [longRelayCut, ite_eq_right (by omega)]
      rcases eq_or_lt_of_le hPrev with he | he
      · rw [he]
      · exact (relay_windows_order s hS hn he).le.trans
          (start_le_end (QG.Scalar.Laboratory.relay_interior s hS hn (by omega) (hr.trans hCount)).1.le)
    · left
      by_cases hr' : r < completedRelayCount s n
      · have h := hHi.trans (min_le_left ..)
        rw [ite_eq_left hr'] at h
        exact h.trans (slotStart_mono_index s hS hn (by omega) (by omega) i.isLt)
      · exact (hHi.trans (min_le_right ..)).trans
          (remaining_relays_after_read hLong hS hn hd (by omega) i.isLt).le
  · exact Trial.noConfusion (hLong.symm.trans h)
  · rw [mainLandingIndex_command C]
    exact Or.inl hDel
  · rw [mainWriteIndex_command C hw]
    exact Or.inl (hDel.trans ((start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le).trans
      (writes_after_delivery s hS hn k)))

private theorem date_active (hS : 0 < S) {a : ℝ} (hLower : -S ≤ a) (hUpper : a ≤ 4*S) :
    a/S ∈ Icc (-1 : ℝ) 4 :=
  ⟨(le_div_iff₀ hS).mpr (by simpa using hLower), (div_le_iff₀ hS).mpr hUpper⟩

private theorem opening_span (s : Program) (hS : 0 < S) (hn : 4 ≤ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n) :
    -S ≤ opening ∧ opening ≤ terminal s S n .entry - window S n := by
  obtain ⟨hp, _⟩ := link_bounds hS hn
  have hg := (guard_bounds s hS).1
  have hLow := (QG.Scalar.Laboratory.main_opening_clockBounds s hS hn hOpen).1
  have hu := (abs_le.mp hOpen).2
  refine ⟨by dsimp [cell] at hLow; linarith, ?_⟩
  cases h : s.trial <;> simp [offer, h, terminal, window, cell, ScalarModel.Lab.guard] at hu ⊢ <;>
    (try split_ifs at hu ⊢) <;> linarith

private theorem direct_landing_before_opening (hDirect : s.trial = .receiver ∨ s.trial = .sender)
    (hS : 0 < S) (hn : 4 ≤ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n) :
    slotEnd (delivery s S n) ≤ opening := by
  have hp := (link_bounds hS hn).1
  have hlo := (abs_le.mp hOpen).1
  rcases hDirect with h | h <;>
    simp [offer, h, slotEnd, delivery, cell, ScalarModel.Lab.guard] at hlo ⊢ <;>
    linarith

private theorem writer_opening_before_hop (hWriter : s.trial = .writer) (hS : 0 < S) (hn : 4 ≤ n)
    {opening : ℝ} (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n) :
    opening ≤ slotStart (mainWriterHop s S n) := by
  have hp := (link_bounds hS hn).1
  have hu := (abs_le.mp hOpen).2
  simp [offer, hWriter, slotStart, mainWriterHop, cell] at hu ⊢
  linarith

private theorem main_landing_other_slots (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    (j : Fin (actions W s n).length) (hj : j ≠ mainLandingIndex W s n) :
    slotEnd (delivery s S n) ≤ slotStart (C.slot j) ∨
      slotEnd (C.slot j) ≤ slotStart (delivery s S n) := by
  rcases main_slot_index_cases j with ⟨h, i, rfl⟩ | ⟨h, rfl⟩ | rfl | ⟨hw, k, rfl⟩
  · rw [longRelayIndex_command C h]
    by_cases hi : i.val+1 ≤ completedRelayCount s n
    · exact Or.inr (relays_before_delivery h hS hn hd hi).le
    · exact Or.inl (((landing_window_order s hS hn).1.trans (landing_window_order s hS hn).2).trans
        (remaining_relays_after_read h hS hn hd (lt_of_not_ge hi) i.isLt).le)
  · rw [mainWriterHopIndex_command C h]
    exact Or.inr (writerHop_before_landing s hS hn)
  · exact (hj rfl).elim
  · rw [mainWriteIndex_command C hw]
    exact Or.inl (writes_after_delivery s hS hn k)

/-- The landing slot acts by the certified stage-to-entry exchange in every main program. -/
theorem gatePart_mainLanding (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      ∀ z, G (slotEnd (delivery s S n)/S) z = V (G (slotStart (delivery s S n)/S) z) := by
  have hInterior := QG.Scalar.Laboratory.landing_interior s hS hn
  obtain ⟨V, hV, _, hEq⟩ := gatePart_isolated_dates C hG hS (mainLandingIndex W s n)
    (faces_active hS hInterior).1 (faces_active hS hInterior).2
    (start_le_end hInterior.1.le)
    (by rw [mainLandingIndex_command C]) (by rw [mainLandingIndex_command C])
    (main_landing_other_slots C hS hn hd)
  rw [mainLandingIndex_action] at hV
  exact ⟨V, hV, hEq⟩

/-- The long program lands the column at the last completed relay, including
the quarter-chain cut of the early delayed program. -/
theorem gatePart_longLanding (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      ∀ z, G (slotEnd (delivery s S n)/S) z =
        V (G (longRelayCut s S n opening (completedRelayCount s n)/S) z) := by
  obtain ⟨_, _, _, hQuiet⟩ := gatePart_longRelayPrefix C hLong hS hn hd hOpen hG
  obtain ⟨V, hV, hLand⟩ := gatePart_mainLanding C hS hn hd hG
  exact ⟨V, hV, fun z => (hLand z).trans (congrArg V (hQuiet z))⟩

private theorem opening_active (s : Program) (hS : 0 < S) (hn : 4 ≤ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n) :
    opening/S ∈ Icc (-1 : ℝ) 4 := by
  have hUpper := (QG.Scalar.Laboratory.main_opening_clockBounds s hS hn hOpen).2
  exact date_active hS (opening_span s hS hn hOpen).1 (by linarith)

private theorem entry_before_writes (s : Program) (hS : 0 < S) (hn : 4 ≤ n) (k : Bool) :
    terminal s S n .entry + window S n ≤ slotStart (gate s S n k) := by
  have hp := (link_bounds hS hn).1
  cases k <;> simp [slotStart, terminal, gate, window, cell] <;> linarith

/-- Before the long or writer offer every original gate is still quiet. -/
theorem gatePart_opening_quiet (hTrial : s.trial = .long ∨ s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n) {a : ℝ}
    (ha : a ∈ Icc (-S) opening) {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (z : x.H.E) : G (a/S) z = G (-1) z := by
  have hBeforeLanding : opening ≤ slotStart (delivery s S n) := by
    rcases hTrial with h | h
    · have hp : 1 ≤ completedRelayCount s n := (completedRelayCount_bounds (s := s) hn).1
      exact (opening_before_first h hS hn hOpen).2.trans
        ((start_le_end (QG.Scalar.Laboratory.relay_interior s hS hn le_rfl (by omega)).1.le).trans
          (relays_before_delivery h hS hn hd hp).le)
    · exact (writer_opening_before_hop h hS hn hOpen).trans
        ((start_le_end (QG.Scalar.Laboratory.transverse_interior s hS hn).1.le).trans (writerHop_before_landing s hS hn))
  rw [show (-1 : ℝ) = (-S)/S by rw [neg_div, div_self hS.ne']]
  apply gatePart_quiet_dates C hG hS ha.1 _ z
  intro j
  left
  rcases main_slot_index_cases j with ⟨h, i, rfl⟩ | ⟨h, rfl⟩ | rfl | ⟨hw, k, rfl⟩
  · rw [longRelayIndex_command C h]
    exact ha.2.trans ((opening_before_first h hS hn hOpen).2.trans
      (slotStart_mono_index s hS hn le_rfl (by omega) i.isLt))
  · rw [mainWriterHopIndex_command C h]
    exact ha.2.trans (writer_opening_before_hop h hS hn hOpen)
  · rw [mainLandingIndex_command C]
    exact ha.2.trans hBeforeLanding
  · rw [mainWriteIndex_command C hw]
    exact ha.2.trans ((opening_span s hS hn hOpen).2.trans
      (le_trans (by have := (link_bounds hS hn).1; unfold window cell; linarith)
        (entry_before_writes s hS hn k)))

/-- A direct receiver or sender opening has undergone exactly the blank
stage-to-entry exchange from the start of the original drive. -/
theorem gatePart_opening_direct (hDirect : s.trial = .receiver ∨ s.trial = .sender)
    (hS : 0 < S) (hn : 4 ≤ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      ∀ z, G (opening/S) z = V (G (-1) z) := by
  have hQuiet (j : Fin (actions W s n).length) (hj : j ≠ mainLandingIndex W s n) :
      opening ≤ slotStart (C.slot j) ∨ slotEnd (C.slot j) ≤ -S := by
    rcases main_slot_index_cases j with ⟨h, _⟩ | ⟨h, _⟩ | rfl | ⟨hw, k, rfl⟩
    · rcases hDirect with hh | hh <;> exact Trial.noConfusion (h.symm.trans hh)
    · rcases hDirect with hh | hh <;> exact Trial.noConfusion (h.symm.trans hh)
    · exact (hj rfl).elim
    · rw [mainWriteIndex_command C hw]
      exact Or.inl ((opening_span s hS hn hOpen).2.trans
        ((by have := (link_bounds hS hn).1; unfold window cell; linarith :
          terminal s S n .entry - window S n ≤ terminal s S n .entry + window S n).trans
          (entry_before_writes s hS hn k)))
  obtain ⟨V, hV, _, hEq⟩ := gatePart_isolated_dates C hG hS (mainLandingIndex W s n)
    (date_active hS le_rfl (by linarith)) (opening_active s hS hn hOpen)
    (opening_span s hS hn hOpen).1
    (by rw [mainLandingIndex_command C]; exact (QG.Scalar.Laboratory.landing_interior s hS hn).2.1.le)
    (by rw [mainLandingIndex_command C]; exact direct_landing_before_opening hDirect hS hn hOpen)
    hQuiet
  rw [mainLandingIndex_action] at hV
  simp only [neg_div, div_self hS.ne'] at hEq
  exact ⟨V, hV, hEq⟩

/-- After the writer offer the transverse hop acts first, followed by the
same certified landing transfer used by the main programs. -/
theorem gatePart_writerLanding (hWriter : s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {opening : ℝ}
    (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ H V : Unitary x.H x.H,
      Canonical.Timing.does D H (.transfer (W.origin s) (W.stage s)) ∧
      Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      (∀ z, G (slotStart (delivery s S n)/S) z = H (G (opening/S) z)) ∧
      ∀ z, G (slotEnd (delivery s S n)/S) z = V (H (G (opening/S) z)) := by
  have hPre := writer_opening_before_hop hWriter hS hn hOpen
  have hEnd := writerHop_before_landing s hS hn
  have hQuiet (j : Fin (actions W s n).length) (hj : j ≠ mainWriterHopIndex W hWriter) :
      slotStart (delivery s S n) ≤ slotStart (C.slot j) ∨ slotEnd (C.slot j) ≤ opening := by
    rcases main_slot_index_cases j with ⟨h, _⟩ | ⟨h, rfl⟩ | rfl | ⟨hw, k, rfl⟩
    · exact Trial.noConfusion (h.symm.trans hWriter)
    · exact (hj rfl).elim
    · rw [mainLandingIndex_command C]
      exact Or.inl le_rfl
    · rw [mainWriteIndex_command C hw]
      exact Or.inl ((start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le).trans
        (writes_after_delivery s hS hn k))
  obtain ⟨H, hH, _, hHop⟩ := gatePart_isolated_dates C hG hS (mainWriterHopIndex W hWriter)
    (opening_active s hS hn hOpen) (faces_active hS (QG.Scalar.Laboratory.landing_interior s hS hn)).1
    (hPre.trans ((start_le_end (QG.Scalar.Laboratory.transverse_interior s hS hn).1.le).trans hEnd))
    (by rw [mainWriterHopIndex_command C hWriter]; exact hPre)
    (by rw [mainWriterHopIndex_command C hWriter]; exact hEnd)
    hQuiet
  rw [mainWriterHopIndex_action] at hH
  obtain ⟨V, hV, hLand⟩ := gatePart_mainLanding C hS hn hd hG
  exact ⟨H, V, hH, hV, hHop, fun z => (hLand z).trans (congrArg V (hHop z))⟩

end QG.Scalar.Measurements.Laboratory
