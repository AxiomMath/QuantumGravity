import QG.Canonical.CheckPorts

/-! Calendar bounds for the two laboratory timetables and their shared
drive. All dates are in units of the length constant. -/

noncomputable section

namespace QG.Scalar.Laboratory
open QG.ScalarModel.Lab QG.Canonical.Timing

/-- The full support interval of a command lies in the normalized drive slab. -/
def InteriorSlot (S : ℝ) (a : ℝ × ℝ) : Prop :=
  0 < a.2 ∧ -S < a.1 - a.2 / 2 ∧ a.1 + a.2 / 2 < 4 * S

private theorem link_bounds {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) :
    0 < link S n ∧ link S n ≤ S / 4 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  exact ⟨div_pos hS hp, (div_le_iff₀ hp).mpr (by nlinarith)⟩

private theorem guard_bounds (s : Program) {S : ℝ} (hS : 0 < S) :
    0 ≤ ScalarModel.Lab.guard s S ∧ ScalarModel.Lab.guard s S ≤ 2 * S := by
  unfold ScalarModel.Lab.guard
  split_ifs <;> constructor <;> linarith

theorem relay_interior (s : Program) {S : ℝ} {n r : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n) :
    InteriorSlot S (slot s S n r) := by
  obtain ⟨hp, _⟩ := link_bounds hS hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have he : (n : ℝ) * link S n = S := by
    exact mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
  have hlow : link S n ≤ (r : ℝ) * link S n := by
    simpa using mul_le_mul_of_nonneg_right hr' hp.le
  have hhigh : (r : ℝ) * link S n ≤ S := by
    exact (mul_le_mul_of_nonneg_right hrn' hp.le).trans_eq he
  unfold slot InteriorSlot
  split_ifs <;> dsimp <;> refine ⟨by positivity, ?_, ?_⟩ <;> linarith

theorem landing_interior (s : Program) {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) :
    InteriorSlot S (delivery s S n) := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds s hS
  unfold delivery InteriorSlot
  dsimp
  exact ⟨by positivity, by linarith, by linarith⟩

theorem transverse_interior (s : Program) {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) :
    InteriorSlot S (ScalarModel.Lab.guard s S - link S n, link S n / 4) := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds s hS
  unfold InteriorSlot
  dsimp
  exact ⟨by positivity, by linarith, by linarith⟩

theorem write_interior (s : Program) (again : Bool) {S : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) : InteriorSlot S (gate s S n again) := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds s hS
  cases again <;> unfold gate InteriorSlot <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    dsimp [cell] <;> refine ⟨by positivity, by linarith, by linarith⟩

private theorem main_command_cases (s : Program) {S : ℝ} {n : ℕ} {a : ℝ × ℝ}
    (ha : a ∈ commands s S n) :
    (∃ r, s.trial = .long ∧ 1 ≤ r ∧ r ≤ n ∧ a = slot s S n r) ∨
      a = (ScalarModel.Lab.guard s S - link S n, link S n / 4) ∨
      a = delivery s S n ∨ ∃ again, a = gate s S n again := by
  have hSchedule (hs : a ∈ schedule s S n) :
      (∃ r, s.trial = .long ∧ 1 ≤ r ∧ r ≤ n ∧ a = slot s S n r) ∨
        a = (ScalarModel.Lab.guard s S - link S n, link S n / 4) ∨
        a = delivery s S n ∨ ∃ again, a = gate s S n again := by
    unfold schedule at hs
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · split_ifs at hs with hLong hWriter
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
        exact Or.inl ⟨i.val + 1, hLong, by omega, i.isLt, rfl⟩
      · exact Or.inr (Or.inl (List.mem_singleton.mp hs))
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

/-- Preserve the blank landing, all relay links and the two writes in the
common rate specification. -/
theorem main_commands_interior (s : Program) {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n)
    {a : ℝ × ℝ} (ha : a ∈ commands s S n) : InteriorSlot S a := by
  rcases main_command_cases s ha with ⟨r, _, hr, hrn, rfl⟩ | rfl | rfl | ⟨again, rfl⟩
  · exact relay_interior s hS hn hr hrn
  · exact transverse_interior s hS hn
  · exact landing_interior s hS hn
  · exact write_interior s again hS hn

/-- The pulsed calibration alternatives use the same slot domain. -/
theorem calibration_commands_interior {ι : Type} (z : Check) (R : Wiring ι) (side : Rails ι)
    {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n)
    {a : ℝ × ℝ} (ha : a ∈ (z.steps R side S n).map Prod.snd) : InteriorSlot S a := by
  have hSecond (ha' : a ∈ (if z.second = true then [gate z.site S n true] else [])) :
      InteriorSlot S a := by
    by_cases hz₂ : z.second = true
    · have he : a = gate z.site S n true := by simpa [hz₂] using ha'
      exact he ▸ write_interior z.site true hS hn
    · simp [hz₂] at ha'
  cases hz : z.port with
  | standby =>
    simp only [Check.steps, hz, List.map_ofFn] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact relay_interior z.site hS hn (by omega) i.isLt
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl) | ha) | ha
    · exact transverse_interior z.site hS hn
    · exact landing_interior z.site hS hn
    · by_cases hw : z.site.writer = true
      · have he : a = gate z.site S n false := by simpa [hw] using ha
        exact he ▸ write_interior z.site false hS hn
      · simp [hw] at ha
    · apply hSecond
      by_cases hs : z.second = true <;> simp_all
  | record last | memory last =>
    apply hSecond
    cases last <;> by_cases hs : z.second = true <;> simp_all [Check.steps]


/-- In the through timetable every relay finishes before the blank
landing begins, even at the early guard. -/
theorem through_before_landing (s : Program) {S : ℝ} {n r : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hrn : r ≤ n)
    (hLong : s.trial = .long) (hThrough : s.through = true) :
    (slot s S n r).1 + (slot s S n r).2 / 2 <
      (delivery s S n).1 - (delivery s S n).2 / 2 := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have he : (n : ℝ) * link S n = S :=
    mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
  have hwi := (mul_le_mul_of_nonneg_right hrn' hp.le).trans_eq he
  have hg : S / 2 ≤ ScalarModel.Lab.guard s S := by
    by_cases hEarly : s.early
    · simp [ScalarModel.Lab.guard, hLong, hEarly]
    · simp only [ScalarModel.Lab.guard, hLong, hEarly, reduceCtorEq, ite_false]
      linarith
  simp only [slot, hThrough, ite_true, delivery]
  linarith

/-- At the early guard of the primary timetable the first quarter of
the links precedes the landing. The next link starts strictly after
the second read, including the nominal read window. -/
theorem delay_early_separation (s : Program) {S : ℝ} {n m r : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hm : n = 4 * m)
    (hLong : s.trial = .long) (hDelay : s.through = false) (hEarly : s.early = true) :
    (r ≤ m → (slot s S n r).1 + (slot s S n r).2 / 2 <
      (delivery s S n).1 - (delivery s S n).2 / 2) ∧
    (m < r → terminal s S n .second + window S n <
      (slot s S n r).1 - (slot s S n r).2 / 2) := by
  obtain ⟨hp, _⟩ := link_bounds hS hn
  have hm' : (n : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hm
  have he : (n : ℝ) * link S n = S :=
    mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
  have hQuarter : (m : ℝ) * link S n = S / 4 := by
    rw [hm'] at he
    linarith
  have hg : ScalarModel.Lab.guard s S = S / 2 := by simp [ScalarModel.Lab.guard, hLong, hEarly]
  simp only [slot, hDelay, Bool.false_eq_true, ite_false, delivery, terminal, hg, window, cell]
  constructor
  · intro hr
    have hr' : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
    have hBound := (mul_le_mul_of_nonneg_right hr' hp.le).trans_eq hQuarter
    linarith
  · intro hr
    have hr' : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show m + 1 ≤ r by omega)
    have hBound := mul_le_mul_of_nonneg_right hr' hp.le
    linarith

/-- Reaching a first read does not identify it with the second use. Both
gates have their complete nominal support on the indicated sides of the
intervening reads. -/
theorem read_and_write_order (s : Program) {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) :
    terminal s S n .entry < (gate s S n false).1 - (gate s S n false).2 / 2 ∧
    (gate s S n false).1 + (gate s S n false).2 / 2 < terminal s S n .first ∧
    terminal s S n .first < (gate s S n true).1 - (gate s S n true).2 / 2 ∧
    (gate s S n true).1 + (gate s S n true).2 / 2 < terminal s S n .second := by
  have hp := (link_bounds hS hn).1
  simp only [terminal, gate, Bool.false_eq_true, ite_false, ite_true, cell]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A terminal clock displaced by at most one read-window width sees the
same due-command cutoff in either timetable. -/
theorem command_terminal_cutoff (s : Program) {S now : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n)
    (hnow : |now - terminal s S n .second| ≤ window S n)
    {a : ℝ × ℝ} (ha : a ∈ commands s S n) :
    a.1 ≤ now ↔ a.1 ≤ terminal s S n .second := by
  obtain ⟨hp, _⟩ := link_bounds hS hn
  have hWindow : 0 < window S n := by unfold window cell; positivity
  obtain ⟨hLeft, hRight⟩ := abs_le.mp hnow
  have hBefore {u : ℝ} (hu : u + window S n < terminal s S n .second) :
      u ≤ now ↔ u ≤ terminal s S n .second :=
    iff_of_true (by linarith) (by linarith)
  have hAfter {u : ℝ} (hu : terminal s S n .second + window S n < u) :
      u ≤ now ↔ u ≤ terminal s S n .second :=
    iff_of_false (by linarith) (by linarith)
  rcases main_command_cases s ha with ⟨r, hLong, hr, hrn, rfl⟩ | rfl | rfl | ⟨again, rfl⟩
  · have hw : 0 < (slot s S n r).2 := (relay_interior s hS hn hr hrn).1
    by_cases ht : s.through = true
    · apply hBefore
      have hl := through_before_landing s hS hn hrn hLong ht
      dsimp [delivery, terminal, window, cell] at hl ⊢
      linarith
    · have hf : s.through = false := Bool.eq_false_of_not_eq_true ht
      by_cases he : s.early = true
      · obtain ⟨m, hm⟩ := hdiv
        obtain ⟨hOld, hNew⟩ := delay_early_separation s hS hn hm hLong hf he (r := r)
        by_cases hx : r ≤ m
        · apply hBefore
          specialize hOld hx
          dsimp [delivery, terminal, window, cell] at hOld ⊢
          linarith
        · apply hAfter
          specialize hNew (lt_of_not_ge hx)
          linarith
      · apply hBefore
        have heq : (n : ℝ) * link S n = S :=
          mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
        have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
        have hBound := (mul_le_mul_of_nonneg_right hrn' hp.le).trans_eq heq
        simp [slot, hf, terminal, ScalarModel.Lab.guard, hLong, he, window, cell]
        linarith
  · apply hBefore
    dsimp [terminal, window, cell]
    linarith
  · apply hBefore
    dsimp [delivery, terminal, window, cell]
    linarith
  · cases again <;> apply hBefore <;> simp [gate, terminal, window, cell] <;> linarith


/-- Every permitted main opening leaves a full cell on the initial
history and at least one scale unit on the restarted history. -/
theorem main_opening_clockBounds (s : Program) {S t : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    cell S n ≤ t + S ∧ t ≤ 3 * S := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds s hS
  have ht := abs_le.mp ht
  cases hs : s.trial <;> simp only [offer, hs, cell] at ht ⊢ <;>
    constructor <;> linarith [ht.1, ht.2]

/-- All calibration variants leave the same two margins, including
standby, the transverse opening and the two record and memory dates. -/
theorem calibration_opening_clockBounds (z : Check) (direct : Bool)
    {S t : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) :
    cell S n ≤ t + S ∧ t ≤ 3 * S := by
  obtain ⟨hp, hq⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds z.site hS
  have ht := abs_le.mp ht
  cases hz : z.port <;> simp only [Check.whenOffered, hz, cell] at ht ⊢ <;>
    split_ifs at ht <;> constructor <;> linarith [ht.1, ht.2]

end QG.Scalar.Laboratory
