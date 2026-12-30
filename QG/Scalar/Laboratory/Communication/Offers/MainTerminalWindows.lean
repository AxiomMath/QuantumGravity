import QG.Scalar.Laboratory.Communication.Offers.MainLanding

/-! Exact restricted evolution across the three terminal read windows. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds guard_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private slotStart slotEnd relays_before_delivery remaining_relays_after_read start_le_end from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private writerHop_before_landing landing_window_order date_active opening_span
  direct_landing_before_opening entry_before_writes from QG.Scalar.Laboratory.Communication.Offers.MainLanding

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {n : ℕ} {W : Wiring ι} {s : Program}
variable (C : Canonical.Timing.Circle D S ε y (actions W s n) (commands s S n))

private theorem main_read_span (s : Program) (hS : 0 < S) (hn : 4 ≤ n)
    {k : Use} {a : ℝ} (ha : |a - terminal s S n k| ≤ window S n) :
    terminal s S n .entry - window S n ≤ a ∧ a ≤ terminal s S n .second + window S n := by
  have hp := (link_bounds hS hn).1
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  cases k <;> dsimp [terminal, cell, window] at hl hu ⊢ <;> constructor <;> linarith

private theorem main_read_active (s : Program) (hS : 0 < S) (hn : 4 ≤ n)
    {k : Use} {a : ℝ} (ha : |a - terminal s S n k| ≤ window S n) :
    a/S ∈ Icc (-1 : ℝ) 4 := by
  obtain ⟨hp, hLink⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds s hS
  obtain ⟨hLow, hUp⟩ := main_read_span s hS hn ha
  dsimp [terminal, cell, window] at hLow hUp
  exact date_active hS (by linarith) (by linarith)

private theorem main_write_window_order (s : Program) (hS : 0 < S) (hn : 4 ≤ n) :
    terminal s S n .entry + window S n ≤ slotStart (gate s S n false) ∧
    slotEnd (gate s S n false) ≤ terminal s S n .first - window S n ∧
    terminal s S n .first + window S n ≤ slotStart (gate s S n true) ∧
    slotEnd (gate s S n true) ≤ terminal s S n .second - window S n := by
  have hp := (link_bounds hS hn).1
  simp only [slotStart, slotEnd, gate, terminal, cell, window, Bool.false_eq_true, ite_true, ite_false]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem main_slot_relative_to_reads (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    (j : Fin (actions W s n).length) :
    slotEnd (C.slot j) ≤ slotEnd (delivery s S n) ∨
      terminal s S n .second + window S n ≤ slotStart (C.slot j) ∨
      ∃ hw : s.writer = true, ∃ k, j = mainWriteIndex W hw k := by
  rcases main_slot_index_cases j with ⟨h, i, rfl⟩ | ⟨h, rfl⟩ | rfl | ⟨hw, k, rfl⟩
  · rw [longRelayIndex_command C h]
    by_cases hi : i.val+1 ≤ completedRelayCount s n
    · exact Or.inl ((relays_before_delivery h hS hn hd hi).le.trans
        (start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le))
    · exact Or.inr (Or.inl (remaining_relays_after_read h hS hn hd (lt_of_not_ge hi) i.isLt).le)
  · rw [mainWriterHopIndex_command C h]
    exact Or.inl ((writerHop_before_landing s hS hn).trans
      (start_le_end (QG.Scalar.Laboratory.landing_interior s hS hn).1.le))
  · rw [mainLandingIndex_command C]
    exact Or.inl le_rfl
  · exact Or.inr (Or.inr ⟨hw, k, rfl⟩)

private theorem entry_interval_quiet (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {a b : ℝ}
    (ha : slotEnd (delivery s S n) ≤ a) (hb : b ≤ terminal s S n .entry + window S n)
    (j : Fin (actions W s n).length) :
    b ≤ slotStart (C.slot j) ∨ slotEnd (C.slot j) ≤ a := by
  rcases main_slot_relative_to_reads C hS hn hd j with h | h | ⟨hw, k, rfl⟩
  · exact Or.inr (h.trans ha)
  · have hEntry : terminal s S n .entry + window S n ≤ terminal s S n .second + window S n := by
      have hp := (link_bounds hS hn).1
      dsimp [terminal, cell]
      linarith
    exact Or.inl (hb.trans (hEntry.trans h))
  · rw [mainWriteIndex_command C hw]
    exact Or.inl (hb.trans (entry_before_writes s hS hn k))

/-- No action touches the entry column from landing to any date in the
full entry window. -/
theorem gatePart_entry_fromLanding (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {a : ℝ} (ha : |a - terminal s S n .entry| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (z : x.H.E) :
    G (a/S) z = G (slotEnd (delivery s S n)/S) z := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact gatePart_quiet_dates C hG hS ((landing_window_order s hS hn).1.trans (by linarith))
    (entry_interval_quiet C hS hn hd le_rfl (by linarith)) z

/-- Every entry-window date of the long trial reads the landed column
from the same last completed relay. -/
theorem gatePart_entry_long (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {opening : ℝ} (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      ∀ a, |a - terminal s S n .entry| ≤ window S n → ∀ z,
        G (a/S) z = V (G (longRelayCut s S n opening (completedRelayCount s n)/S) z) := by
  obtain ⟨V, hV, hLand⟩ := gatePart_longLanding C hLong hS hn hd hOpen hG
  exact ⟨V, hV, fun _ ha z => (gatePart_entry_fromLanding C hS hn hd ha hG z).trans (hLand z)⟩

/-- Every entry-window date of the writer trial follows the transverse hop
and landing on the same post-offer column. -/
theorem gatePart_entry_writer (hWriter : s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {opening : ℝ} (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ H V : Unitary x.H x.H,
      Canonical.Timing.does D H (.transfer (W.origin s) (W.stage s)) ∧
      Canonical.Timing.does D V (.transfer (W.stage s) (W.port s .entry)) ∧
      ∀ a, |a - terminal s S n .entry| ≤ window S n → ∀ z,
        G (a/S) z = V (H (G (opening/S) z)) := by
  obtain ⟨H, V, hH, hV, _, hLand⟩ := gatePart_writerLanding C hWriter hS hn hd hOpen hG
  exact ⟨H, V, hH, hV, fun _ ha z => (gatePart_entry_fromLanding C hS hn hd ha hG z).trans (hLand z)⟩

/-- The blank staging precedes the receiver or sender offer, and the
post-offer column undergoes no command before its entry reading. -/
theorem gatePart_entry_direct (hDirect : s.trial = .receiver ∨ s.trial = .sender)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {opening : ℝ} (hOpen : |opening - offer s S n| ≤ 0.01 * cell S n)
    {a : ℝ} (ha : |a - terminal s S n .entry| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (z : x.H.E) :
    G (a/S) z = G (opening/S) z := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact gatePart_quiet_dates C hG hS ((opening_span s hS hn hOpen).2.trans (by linarith))
    (entry_interval_quiet C hS hn hd (direct_landing_before_opening hDirect hS hn hOpen) (by linarith)) z

/-- Across the entire interval containing all three reads, a disabled writer
leaves the differentiated path constant. -/
theorem gatePart_main_reads_disabled (hw : s.writer = false)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {a b : ℝ} (hab : a ≤ b)
    (ha : terminal s S n .entry - window S n ≤ a)
    (hb : b ≤ terminal s S n .second + window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (z : x.H.E) :
    G (b/S) z = G (a/S) z := by
  apply gatePart_quiet_dates C hG hS hab _ z
  intro j
  rcases main_slot_relative_to_reads C hS hn hd j with h | h | ⟨h, _⟩
  · exact Or.inr (h.trans ((landing_window_order s hS hn).1.trans ha))
  · exact Or.inl (hb.trans h)
  · exact (Bool.noConfusion (hw.symm.trans h) : False).elim

private theorem gatePart_each_main_write (hw : s.writer = true) (k : Bool)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (mainWriteStep W s k) ∧
      ∀ a b,
        |a - terminal s S n (if k then .first else .entry)| ≤ window S n →
        |b - terminal s S n (if k then .second else .first)| ≤ window S n →
        ∀ z, G (b/S) z = V (G (a/S) z) := by
  let i := mainWriteIndex (n := n) W hw k
  obtain ⟨_, _, V, hV, hVE, _⟩ := C.gates i
  have hV' : Canonical.Timing.does D V (mainWriteStep W s k) := by
    simpa only [i, mainWriteIndex_action] using hV
  refine ⟨V, hV', fun a b ha hb z => ?_⟩
  have hOrder := main_write_window_order s hS hn
  have hWideA := (main_read_span s hS hn ha).1
  have hWideB := (main_read_span s hS hn hb).2
  obtain ⟨_, haU⟩ := abs_le.mp ha
  obtain ⟨hbL, _⟩ := abs_le.mp hb
  have hBefore : a ≤ slotStart (gate s S n k) := by
    cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true] at haU
    · exact (by linarith : a ≤ terminal s S n .entry + window S n).trans hOrder.1
    · exact (by linarith : a ≤ terminal s S n .first + window S n).trans hOrder.2.2.1
  have hAfter : slotEnd (gate s S n k) ≤ b := by
    cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hbL
    · exact hOrder.2.1.trans (by linarith)
    · exact hOrder.2.2.2.trans (by linarith)
  have hQuiet (j : Fin (actions W s n).length) (hj : j ≠ i) :
      b ≤ slotStart (C.slot j) ∨ slotEnd (C.slot j) ≤ a := by
    rcases main_slot_relative_to_reads C hS hn hd j with h | h | ⟨hw', d, rfl⟩
    · exact Or.inr (h.trans ((landing_window_order s hS hn).1.trans hWideA))
    · exact Or.inl (hWideB.trans h)
    · rw [mainWriteIndex_command C hw']
      cases k <;> cases d
      · exact (hj rfl).elim
      · have hB : b ≤ terminal s S n .first + window S n := by
          have h := (abs_le.mp hb).2
          simp only [Bool.false_eq_true, ite_false] at h
          linarith
        exact Or.inl (hB.trans hOrder.2.2.1)
      · have hA : terminal s S n .first - window S n ≤ a := by
          have h := (abs_le.mp ha).1
          simp only [ite_true] at h
          linarith
        exact Or.inr (hOrder.2.1.trans hA)
      · exact (hj rfl).elim
  obtain ⟨U, _, hU, hEq⟩ := gatePart_isolated_dates C hG hS i
    (main_read_active s hS hn ha) (main_read_active s hS hn hb)
    (hBefore.trans ((start_le_end (QG.Scalar.Laboratory.write_interior s k hS hn).1.le).trans hAfter))
    (by simpa only [i, mainWriteIndex_command] using hBefore)
    (by simpa only [i, mainWriteIndex_command] using hAfter)
    hQuiet
  exact (hEq z).trans (congrArg (fun B : Op x.H => B (G (a/S) z)) (hU.symm.trans hVE))

/-- With the writer enabled, the original first and second actions link
every date in the three full read windows. These are detection and copy
in the detected program, or the two rail transfers in the coherent program. -/
theorem gatePart_main_reads_enabled (hw : s.writer = true)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V₁ V₂ : Unitary x.H x.H,
      Canonical.Timing.does D V₁ (mainWriteStep W s false) ∧
      Canonical.Timing.does D V₂ (mainWriteStep W s true) ∧
      (∀ a b, |a - terminal s S n .entry| ≤ window S n →
        |b - terminal s S n .first| ≤ window S n → ∀ z, G (b/S) z = V₁ (G (a/S) z)) ∧
      (∀ b d, |b - terminal s S n .first| ≤ window S n →
        |d - terminal s S n .second| ≤ window S n → ∀ z, G (d/S) z = V₂ (G (b/S) z)) := by
  obtain ⟨V₁, hV₁, hFirst⟩ := gatePart_each_main_write C hw false hS hn hd hG
  obtain ⟨V₂, hV₂, hSecond⟩ := gatePart_each_main_write C hw true hS hn hd hG
  exact ⟨V₁, V₂, hV₁, hV₂, hFirst, hSecond⟩

end QG.Scalar.Measurements.Laboratory
