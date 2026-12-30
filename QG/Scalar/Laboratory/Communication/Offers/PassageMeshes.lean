import QG.Canonical.Timing
import QG.Scalar.Integration.Operations.CommonClockMesh

/-! Geometric part of the main and supplementary clock passages.
The two meshes split at the actual opening and use the actual slot lists. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel.Lab Canonical.Timing
open scoped Classical

open private link_bounds guard_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private mainWidth checkWidth from QG.Scalar.Integration.Operations.CommonClockMesh

private theorem main_slot_cases (s : Program) {S : ℝ} {n : ℕ} {a : ℝ × ℝ}
    (ha : a ∈ commands s S n) :
    (∃ r, s.trial = .long ∧ 1 ≤ r ∧ r ≤ n ∧ a = slot s S n r) ∨
      (s.trial = .writer ∧ a = (ScalarModel.Lab.guard s S - link S n, link S n / 4)) ∨
      a = delivery s S n ∨ ∃ again, a = gate s S n again := by
  have hSchedule (hs : a ∈ schedule s S n) :
      (∃ r, s.trial = .long ∧ 1 ≤ r ∧ r ≤ n ∧ a = slot s S n r) ∨
        (s.trial = .writer ∧ a = (ScalarModel.Lab.guard s S - link S n, link S n / 4)) ∨
        a = delivery s S n ∨ ∃ again, a = gate s S n again := by
    unfold schedule at hs
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · split_ifs at hs with hLong hWriter
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
        exact Or.inl ⟨i.val + 1, hLong, by omega, i.isLt, rfl⟩
      · exact Or.inr (Or.inl ⟨hWriter, List.mem_singleton.mp hs⟩)
      · simp at hs
    · split_ifs at hs
      · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hs)))
      · simp at hs
    · split_ifs at hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨false, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨true, h⟩))
      · simp at hs
  unfold commands includeBlank at ha
  split_ifs at ha
  · rcases List.mem_cons.mp ha with h | ha
    · exact Or.inr (Or.inr (Or.inl h))
    · exact hSchedule ha
  · exact hSchedule ha

private theorem main_stop_bounds (s : Program) {S t : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    -S ≤ t ∧ t ≤ terminal s S n .second ∧ terminal s S n .second ≤ 4 * S := by
  obtain ⟨hp, hLink⟩ := link_bounds hS hn
  obtain ⟨hGuard, hGuard'⟩ := guard_bounds s hS
  have hStart := (QG.Scalar.Laboratory.main_opening_clockBounds s hS hn ht).1
  have hUpper := (abs_le.mp ht).2
  refine ⟨by dsimp [cell] at hStart; linarith, ?_, ?_⟩
  · cases hs : s.trial <;> simp only [offer, hs, cell] at hUpper <;>
      dsimp [terminal, cell] <;> linarith
  · dsimp [terminal, cell]
    linarith

private theorem main_opening_faces (s : Program) {S t : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {a : ℝ × ℝ} (ha : a ∈ commands s S n) :
    a.1 + a.2/2 < t ∨ t < a.1 - a.2/2 := by
  obtain ⟨hp, hLink⟩ := link_bounds hS hn
  obtain ⟨hGuard, _⟩ := guard_bounds s hS
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  rcases main_slot_cases s ha with ⟨r, hLong, hr, _, rfl⟩ | ⟨hWriter, rfl⟩ |
      rfl | ⟨again, rfl⟩
  · right
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hRel : link S n ≤ (r : ℝ) * link S n := by
      simpa using mul_le_mul_of_nonneg_right hr' hp.le
    simp only [offer, hLong, sub_zero, cell] at hu
    unfold slot
    split <;> dsimp <;> linarith
  · right
    simp only [offer, hWriter, cell] at hu
    dsimp
    linarith
  · dsimp [delivery]
    cases hs : s.trial <;> simp only [offer, hs, cell] at hl hu
    · right
      have hLate : S / 2 ≤ ScalarModel.Lab.guard s S := by
        unfold ScalarModel.Lab.guard
        rw [ite_eq_right (by simp [hs])]
        split <;> linarith
      linarith
    · left
      have hZero : ScalarModel.Lab.guard s S = 0 := by simp [ScalarModel.Lab.guard, hs]
      linarith
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · right
    cases again <;> cases hs : s.trial <;>
      simp only [offer, hs, cell] at hu <;>
      simp only [gate, Bool.false_eq_true, ite_false, ite_true, cell] <;> linarith

private theorem main_terminal_faces (s : Program) {S : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n)
    {a : ℝ × ℝ} (ha : a ∈ commands s S n) :
    a.1 + a.2/2 + window S n < terminal s S n .second ∨
      terminal s S n .second + window S n < a.1 - a.2/2 := by
  obtain ⟨hp, _⟩ := link_bounds hS hn
  rcases main_slot_cases s ha with ⟨r, hLong, _, hrn, rfl⟩ | ⟨_, rfl⟩ | rfl |
    ⟨again, rfl⟩
  · by_cases hThrough : s.through = true
    · left
      have hLand := QG.Scalar.Laboratory.through_before_landing s hS hn hrn hLong hThrough
      dsimp [delivery] at hLand
      dsimp [terminal, window, cell]
      linarith
    · have hDelay := Bool.eq_false_of_not_eq_true hThrough
      by_cases hEarly : s.early = true
      · obtain ⟨m, hm⟩ := hdiv
        obtain ⟨hOld, hNew⟩ := QG.Scalar.Laboratory.delay_early_separation s hS hn hm hLong hDelay hEarly (r := r)
        by_cases hr : r ≤ m
        · left
          specialize hOld hr
          dsimp [delivery] at hOld
          dsimp [terminal, window, cell]
          linarith
        · exact Or.inr (hNew (lt_of_not_ge hr))
      · left
        have hEq : (n : ℝ) * link S n = S :=
          mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
        have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
        have hBound := (mul_le_mul_of_nonneg_right hrn' hp.le).trans_eq hEq
        simp [slot, hDelay, terminal, ScalarModel.Lab.guard, hLong, hEarly, window, cell]
        linarith
  · left
    dsimp [terminal, window, cell]
    linarith
  · left
    dsimp [delivery, terminal, window, cell]
    linarith
  · left
    cases again <;> simp [gate, terminal, window, cell] <;> linarith

private theorem trial_stop_bounds (z : Check) (direct : Bool) {S t : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) :
    -S ≤ t ∧ t ≤ z.whenRead S n .second ∧ z.whenRead S n .second ≤ 4 * S := by
  obtain ⟨hp, hLink⟩ := link_bounds hS hn
  obtain ⟨hGuard, hGuard'⟩ := guard_bounds z.site hS
  have hStart := (QG.Scalar.Laboratory.calibration_opening_clockBounds z direct hS hn ht).1
  have hu := (abs_le.mp ht).2
  refine ⟨by dsimp [cell] at hStart; linarith, ?_, ?_⟩
  · cases hz : z.port <;> simp only [Check.whenOffered, hz, cell] at hu <;>
      simp only [Check.whenRead, hz, reduceCtorEq, ite_true, ite_false,
        terminal, cell] <;>
      split_ifs at hu <;> linarith
  · cases hz : z.port <;> simp [Check.whenRead, hz, terminal, cell] <;> linarith

/-- Every local-check pulse lies entirely on one side of the actual
opening. At the end it lies outside the full read window. -/
theorem trial_slot_faces (z : Check) (W : Wiring ι) (side : Rails ι) (direct : Bool)
    {S t : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {a : ℝ × ℝ} (ha : a ∈ (z.steps W side S n).map Prod.snd) :
    (a.1 + a.2/2 < t ∨ t < a.1 - a.2/2) ∧
      (a.1 + a.2/2 + window S n < z.whenRead S n .second ∨
        z.whenRead S n .second + window S n < a.1 - a.2/2) := by
  have hp := (link_bounds hS hn).1
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  cases hz : z.port with
  | standby =>
    have hDelay : z.site.through = false := (by simpa only [Check.local, hz] using hzLocal :
      (z.site.trial = .sender ∨ z.site.trial = .receiver) ∧
        z.site.trial = .sender ∧ z.site.through = false).2.2
    simp only [Check.steps, hz, List.map_ofFn] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    simp only [Check.whenOffered, hz, cell] at hl hu
    simp only [Function.comp_apply, slot, hDelay, Bool.false_eq_true, ite_false, Check.whenRead, hz, ite_true,
      window, cell]
    by_cases hi : i.val + 1 = 1
    · rw [hi]
      norm_num
      refine ⟨?_, Or.inl (by linarith)⟩
      cases direct <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hu
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · have hr : (2 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ i.val + 1 by omega)
      have hLater := mul_le_mul_of_nonneg_right hr hp.le
      constructor
      · right
        cases direct <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hu <;> linarith
      · exact Or.inr (by linarith)
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [Check.whenOffered, hz, cell] at hl hu
    have hGate (again : Bool) :
        ((gate z.site S n again).1 + (gate z.site S n again).2/2 < t ∨
          t < (gate z.site S n again).1 - (gate z.site S n again).2/2) ∧
        ((gate z.site S n again).1 + (gate z.site S n again).2/2 + window S n <
          z.whenRead S n .second ∨
          z.whenRead S n .second + window S n <
          (gate z.site S n again).1 - (gate z.site S n again).2/2) := by
      refine ⟨Or.inr ?_, Or.inl ?_⟩
      · cases direct <;> cases again <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at hu <;>
          simp only [gate, Bool.false_eq_true, ite_false, ite_true, cell] <;> linarith
      · cases again <;> simp [gate, Check.whenRead, hz, terminal, window, cell] <;> linarith
    rcases ha with ((rfl | rfl) | ha) | ha
    · refine ⟨?_, Or.inl ?_⟩
      · cases direct <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hu
        · exact Or.inr (by dsimp; linarith)
        · exact Or.inl (by dsimp; linarith)
      · simp [Check.whenRead, hz, terminal, window, cell]
        linarith
    · refine ⟨?_, Or.inl ?_⟩
      · cases direct <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hu
        · exact Or.inr (by dsimp [delivery]; linarith)
        · exact Or.inl (by dsimp [delivery]; linarith)
      · simp [delivery, Check.whenRead, hz, terminal, window, cell]
        linarith
    · by_cases hw : z.site.writer = true
      · have he : a = gate z.site S n false := by simpa [hw] using ha
        exact he ▸ hGate false
      · simp [hw] at ha
    · by_cases hs : z.second = true
      · have he : a = gate z.site S n true := by simpa [hs] using ha
        exact he ▸ hGate true
      · simp [hs] at ha
  | record last | memory last =>
    cases last with
    | false =>
      by_cases hs : z.second = true
      · have he : a = gate z.site S n true := by simpa [Check.steps, hz, hs] using ha
        subst a
        simp only [Check.whenOffered, hz, Bool.false_eq_true, ite_false, cell] at hu
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · simp [gate, cell]
          linarith
        · simp [Check.whenRead, hz, terminal, gate, window, cell]
          linarith
      · simp [Check.steps, hz, hs] at ha
    | true => simp [Check.steps, hz] at ha

private theorem split_meshes {S t stop δ Δ : ℝ} {n : ℕ} (slots : List (ℝ × ℝ))
    (hS : 0 < S) (hn : 0 < n) (hStart : -S ≤ t) (hSplit : t ≤ stop) (hStop : stop ≤ 4 * S)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : δ ≤ 1) (hCount : slots.length ≤ n + 4)
    (hInterior : ∀ b ∈ slots, QG.Scalar.Laboratory.InteriorSlot S b)
    (hSlotWidth : ∀ b ∈ slots, window S n ≤ b.2/2)
    (hOpening : ∀ b ∈ slots, b.1 + b.2/2 < t ∨ t < b.1 - b.2/2)
    (hTerminal : ∀ b ∈ slots, b.1 + b.2/2 + window S n < stop ∨
      stop + window S n < b.1 - b.2/2) :
    ∀ a ∈ Set.Icc t stop,
      ∃ (k m : ℕ) (pre : Fin (k+1) → ℝ) (post : Fin (m+1) → ℝ),
        mesh pre (-S) t S n ∧ mesh post t stop S n ∧ a ∈ Set.range post ∧
        ∀ b ∈ slots,
          if b.1 < t then traversed pre S δ Δ n b
          else if b.1 ≤ stop then traversed post S δ Δ n b
          else stop + S*Δ < b.1 - b.2/2 := by
  intro a ha
  have hWin : 0 ≤ window S n := by
    unfold window cell link
    positivity
  have hδwin : δ * window S n ≤ window S n := mul_le_of_le_one_left hWin hδ
  let before := slots.filter fun b => decide (b.1 < t)
  let after := slots.filter fun b => decide (t ≤ b.1 ∧ b.1 ≤ stop)
  have hBefore : 4 * before.length + ([] : List ℝ).length ≤ 8*n+40 := by
    have h : before.length ≤ slots.length := List.length_filter_le _ _
    simp only [List.length_nil]
    omega
  have hAfter : 4 * after.length + [a].length ≤ 8*n+40 := by
    have h : after.length ≤ slots.length := List.length_filter_le _ _
    simp only [List.length_singleton]
    omega
  have hBeforeFaces : ∀ b ∈ before, -S ≤ b.1 - b.2/2 ∧ b.1 + b.2/2 ≤ t ∧
      δ * window S n ≤ b.2/2 := by
    intro b hb
    obtain ⟨hb, hbLt⟩ := List.mem_filter.mp hb
    obtain ⟨hPositive, hLeft, _⟩ := hInterior b hb
    refine ⟨hLeft.le, ?_, hδwin.trans (hSlotWidth b hb)⟩
    rcases hOpening b hb with h | h
    · exact h.le
    · have hlt := of_decide_eq_true hbLt
      linarith
  have hAfterFaces : ∀ b ∈ after, t ≤ b.1 - b.2/2 ∧ b.1 + b.2/2 ≤ stop ∧
      δ * window S n ≤ b.2/2 := by
    intro b hb
    obtain ⟨hb, hbBounds⟩ := List.mem_filter.mp hb
    obtain ⟨hLower, hUpper⟩ := of_decide_eq_true hbBounds
    have hPositive := (hInterior b hb).1
    refine ⟨?_, ?_, hδwin.trans (hSlotWidth b hb)⟩
    · rcases hOpening b hb with h | h
      · linarith
      · exact h.le
    · rcases hTerminal b hb with h | h <;> linarith
  obtain ⟨k, pre, hPre, hPreSlots, _⟩ := QG.Scalar.Laboratory.clockMesh_for_slots hS hn hStart
    (by linarith : t - (-S) ≤ 5 * S) hΔ.le hWidth before [] hBefore hBeforeFaces
    (by simp)
  obtain ⟨m, post, hPost, hPostSlots, hQuery⟩ := QG.Scalar.Laboratory.clockMesh_for_slots hS hn hSplit
    (by linarith : stop - t ≤ 5 * S) hΔ.le hWidth after [a] hAfter hAfterFaces
    (by simpa using ha)
  refine ⟨k, m, pre, post, hPre, hPost, hQuery a (by simp), ?_⟩
  intro b hb
  split_ifs with hPre hDue
  · exact hPreSlots b (List.mem_filter.mpr ⟨hb, decide_eq_true hPre⟩)
  · exact hPostSlots b (List.mem_filter.mpr ⟨hb, decide_eq_true ⟨le_of_not_gt hPre, hDue⟩⟩)
  · have hPositive := (hInterior b hb).1
    rcases hTerminal b hb with h | h
    · exact False.elim (by linarith)
    · exact (add_lt_add_right (hΔ.trans_le hδwin) stop).trans h

/-- The geometry required by `Timing.Passage`, at every requested post-load
date, includes the exact two meshes and the strict later-slot alternative. -/
theorem mainPassage_meshes (s : Program) {S t δ Δ : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : δ ≤ 1) :
    let stop := terminal s S n .second;
    -S ≤ t ∧ t ≤ stop ∧
    ∀ a ∈ Set.Icc t stop,
      ∃ (k m : ℕ) (pre : Fin (k+1) → ℝ) (post : Fin (m+1) → ℝ),
        mesh pre (-S) t S n ∧ mesh post t stop S n ∧ a ∈ Set.range post ∧
        ∀ b ∈ commands s S n,
          if b.1 < t then traversed pre S δ Δ n b
          else if b.1 ≤ stop then traversed post S δ Δ n b
          else stop + S*Δ < b.1 - b.2/2 := by
  obtain ⟨hStart, hSplit, hStop⟩ := main_stop_bounds s hS hn ht
  exact ⟨hStart, hSplit, split_meshes (commands s S n) hS (by omega)
    hStart hSplit hStop hΔ hWidth hδ (QG.Scalar.Laboratory.mainCommands_length s S n)
    (fun _ hb => QG.Scalar.Laboratory.main_commands_interior s hS hn hb)
    (mainWidth s S n (link_bounds hS hn).1.le)
    (fun _ hb => main_opening_faces s hS hn ht hb)
    (fun _ hb => main_terminal_faces s hS hn hdiv hb)⟩

/-- The geometry required by `Timing.trialPassage` uses the concrete
supplementary commands and the actual opening of the chosen alternative. -/
theorem trialPassage_meshes (z : Check) (W : Wiring ι) (side : Rails ι) (direct : Bool)
    {S t δ Δ : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : δ ≤ 1) :
    let stop := z.whenRead S n .second;
    let slots := (z.steps W side S n).map Prod.snd;
    -S ≤ t ∧ t ≤ stop ∧
    ∀ a ∈ Set.Icc t stop,
      ∃ (k m : ℕ) (pre : Fin (k+1) → ℝ) (post : Fin (m+1) → ℝ),
        mesh pre (-S) t S n ∧ mesh post t stop S n ∧ a ∈ Set.range post ∧
        ∀ b ∈ slots,
          if b.1 < t then traversed pre S δ Δ n b
          else if b.1 ≤ stop then traversed post S δ Δ n b
          else stop + S*Δ < b.1 - b.2/2 := by
  obtain ⟨hStart, hSplit, hStop⟩ := trial_stop_bounds z direct hS hn ht
  exact ⟨hStart, hSplit, split_meshes ((z.steps W side S n).map Prod.snd) hS (by omega)
    hStart hSplit hStop hΔ hWidth hδ (QG.Scalar.Laboratory.calibrationCommands_length z W side S n)
    (fun _ hb => QG.Scalar.Laboratory.calibration_commands_interior z W side hS hn hb)
    (checkWidth z W side S n (link_bounds hS hn).1.le)
    (fun _ hb => (trial_slot_faces z W side direct hS hn hzLocal ht hb).1)
    (fun _ hb => (trial_slot_faces z W side direct hS hn hzLocal ht hb).2)⟩

/-- The full trial read window preserves the filter used by its stamp,
including the first relay and the excluded later relays of standby. -/
theorem trial_command_terminal_cutoff (z : Check) (W : Wiring ι) (side : Rails ι)
    {S now : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) (hzLocal : z.local)
    (hNow : |now - z.whenRead S n .second| ≤ window S n)
    {a : ℝ × ℝ} (ha : a ∈ (z.steps W side S n).map Prod.snd) :
    a.1 ≤ now ↔ a.1 ≤ z.whenRead S n .second := by
  have hOffer : |z.whenOffered S n true - z.whenOffered S n true| ≤ 0.01 * cell S n := by
    rw [sub_self, abs_zero]
    have hp := (link_bounds hS hn).1
    unfold cell
    positivity
  have hFaces := (trial_slot_faces z W side true hS hn hzLocal hOffer ha).2
  have hPositive := (QG.Scalar.Laboratory.calibration_commands_interior z W side hS hn ha).1
  have hWidth : 0 ≤ window S n := by unfold window cell link; positivity
  obtain ⟨hl, hr⟩ := abs_le.mp hNow
  rcases hFaces with h | h
  · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

end QG.Scalar.Measurements.Laboratory
