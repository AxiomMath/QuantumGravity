import QG.Scalar.Laboratory.Communication.Offers.TrialLanding

/-! Supplementary read equations for the windows tested by extraTests. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private slotStart slotEnd start_le_end from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private landing_window_order writerHop_before_landing from QG.Scalar.Laboratory.Communication.Offers.MainLanding
open private main_read_span main_write_window_order from QG.Scalar.Laboratory.Communication.Offers.MainTerminalWindows
open private trialWriteRow trial_rows_paired trial_rows_record_memory trial_paired_slot_cases
  trial_read_active trial_open_active from QG.Scalar.Laboratory.Communication.Offers.TrialLanding

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {n : ℕ} {W : Wiring ι} {z : Check} {side : Rails ι}

variable (C : Canonical.Timing.Circle D S ε y
  ((z.steps W side S n).map Prod.fst) ((z.steps W side S n).map Prod.snd))

private theorem paired_read_faces (hPair : z.port = .paired)
    (hS : 0 < S) (hn : 4 ≤ n) (k : Bool) {a b : ℝ}
    (ha : |a - z.whenRead S n (if k then .first else .entry)| ≤ window S n)
    (hb : |b - z.whenRead S n (if k then .second else .first)| ≤ window S n) :
    slotEnd (delivery z.site S n) ≤ a ∧
      a ≤ slotStart (gate z.site S n k) ∧ slotEnd (gate z.site S n k) ≤ b ∧
      ∀ d ≠ k, b ≤ slotStart (gate z.site S n d) ∨ slotEnd (gate z.site S n d) ≤ a := by
  simp only [Check.whenRead, hPair, reduceCtorEq, ite_false] at ha hb
  have hLower := (main_read_span z.site hS hn ha).1
  have hOrder := main_write_window_order z.site hS hn
  obtain ⟨haL, haU⟩ := abs_le.mp ha
  obtain ⟨hbL, hbU⟩ := abs_le.mp hb
  refine ⟨(landing_window_order z.site hS hn).1.trans hLower, ?_, ?_, ?_⟩
  · cases k <;> simp only [Bool.false_eq_true, ite_true, ite_false] at haU
    · exact (by linarith : a ≤ terminal z.site S n .entry + window S n).trans hOrder.1
    · exact (by linarith : a ≤ terminal z.site S n .first + window S n).trans hOrder.2.2.1
  · cases k <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hbL
    · exact hOrder.2.1.trans (by linarith)
    · exact hOrder.2.2.2.trans (by linarith)
  · intro d hd
    cases k <;> cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false] at haL hbU
    · exact (hd rfl).elim
    · exact Or.inl ((by linarith : b ≤ terminal z.site S n .first + window S n).trans hOrder.2.2.1)
    · exact Or.inr (hOrder.2.1.trans (by linarith))
    · exact (hd rfl).elim

/-- The paired first transition uses the first writer bit and the second
transition uses the check's independent second bit. An enabled transition
uses a single certified action for all dates in its two read windows. -/
theorem gatePart_trial_paired_write (hPair : z.port = .paired)
    (hS : 0 < S) (hn : 4 ≤ n) (again : Bool)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    let enabled := if again then z.second else z.site.writer
    ∃ V : Unitary x.H x.H,
      (enabled = true → Canonical.Timing.does D V (mainWriteStep W z.site again)) ∧
      ∀ a b,
        |a - z.whenRead S n (if again then .first else .entry)| ≤ window S n →
        |b - z.whenRead S n (if again then .second else .first)| ≤ window S n →
        ∀ v, G (b/S) v = if enabled then V (G (a/S) v) else G (a/S) v := by
  dsimp only
  have hHop (a : ℝ) (ha : slotEnd (delivery z.site S n) ≤ a) :
      slotEnd (mainWriterHop z.site S n) ≤ a :=
    (writerHop_before_landing z.site hS hn).trans
      ((start_le_end (QG.Scalar.Laboratory.landing_interior z.site hS hn).1.le).trans ha)
  by_cases hOn : (if again then z.second else z.site.writer) = true
  · have hMem : trialWriteRow W z S n again ∈ (z.steps W side S n) := by
      rw [trial_rows_paired hPair]
      cases again
      · have hw : z.site.writer = true := hOn
        simp [hw]
      · have hw : z.second = true := hOn
        simp [hw]
    obtain ⟨V, hV, hApply⟩ := gatePart_trial_row C hG hS hn hMem
    refine ⟨V, fun _ => hV, fun a b ha hb v => ?_⟩
    obtain ⟨hLand, hBefore, hAfter, hOther⟩ := paired_read_faces hPair hS hn again ha hb
    rw [ite_eq_left hOn]
    apply hApply a b (trial_read_active z hS hn ha) (trial_read_active z hS hn hb)
      hBefore hAfter _ v
    intro p hm hne
    rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr (hHop a hLand)
    · exact Or.inr hLand
    · by_cases hk : again = false
      · exact (hne (by simp [trialWriteRow, hk])).elim
      · exact hOther false (Ne.symm hk)
    · by_cases hk : again = true
      · exact (hne (by simp [trialWriteRow, hk])).elim
      · exact hOther true (Ne.symm hk)
  · refine ⟨LinearIsometryEquiv.refl ℂ _, fun h => (hOn h).elim, fun a b ha hb v => ?_⟩
    obtain ⟨hLand, hBefore, hAfter, hOther⟩ := paired_read_faces hPair hS hn again ha hb
    rw [ite_eq_right hOn]
    apply gatePart_trial_quiet C hG hS
      (hBefore.trans ((start_le_end (QG.Scalar.Laboratory.write_interior z.site again hS hn).1.le).trans hAfter)) _ v
    intro p hm
    rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨hw, rfl⟩ | ⟨hs, rfl⟩
    · exact Or.inr (hHop a hLand)
    · exact Or.inr hLand
    · exact hOther false (by intro h; subst again; exact hOn hw)
    · exact hOther true (by intro h; subst again; exact hOn hs)

private theorem record_memory_read_after_offer {last direct : Bool}
    (hKind : z.port = .record last ∨ z.port = .memory last)
    (hS : 0 < S) (hn : 4 ≤ n) {t b : ℝ} {k : Use}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hTest : k = (if last then .second else .first) ∨ k = .second)
    (hb : |b - z.whenRead S n k| ≤ window S n) : t ≤ b := by
  have hp := (link_bounds hS hn).1
  have htU := (abs_le.mp ht).2
  have hbL := (abs_le.mp hb).1
  rcases hTest with rfl | rfl <;> rcases hKind with h | h <;> cases last <;>
    simp [Check.whenOffered, Check.whenRead, h, terminal, window, cell] at htU hbL <;> linarith

/-- Direct record and memory trials start at their actual offer. An initial
first-layer load can execute only the enabled second action. A second-layer
load has an empty drive list, independently of the second bit. -/
theorem gatePart_trial_record_memory_reads {last direct : Bool}
    (hKind : z.port = .record last ∨ z.port = .memory last) (hAlt : z.alternative direct)
    (hS : 0 < S) (hn : 4 ≤ n) {t : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H,
      (last = false → z.second = true → Canonical.Timing.does D V (mainWriteStep W z.site true)) ∧
      ∀ k, (k = (if last then .second else .first) ∨ k = .second) →
        ∀ b, |b - z.whenRead S n k| ≤ window S n → ∀ v,
          G (b/S) v = if last = false ∧ z.second = true ∧ k = .second
            then V (G (t/S) v) else G (t/S) v := by
  have hDirect : direct = true := by
    rcases hKind with h | h <;> simpa [Check.alternative, h] using hAlt
  subst direct
  by_cases hOn : last = false ∧ z.second = true
  · obtain ⟨hlast, hSecond⟩ := hOn
    subst last
    have hSteps : z.steps W side S n = [trialWriteRow W z S n true] := by
      simp [trial_rows_record_memory hKind, hSecond]
    have hMem : trialWriteRow W z S n true ∈ z.steps W side S n := by simp [hSteps]
    obtain ⟨V, hV, hApply⟩ := gatePart_trial_row C hG hS hn hMem
    have hOfferGate : t ≤ slotStart (gate z.site S n true) := by
      have hp := (link_bounds hS hn).1
      have hu := (abs_le.mp ht).2
      rcases hKind with h | h <;> simp [Check.whenOffered, h, slotStart, gate, cell] at hu ⊢ <;> linarith
    refine ⟨V, fun _ _ => hV, fun k hk b hb v => ?_⟩
    rcases hk with hk | rfl
    · have hk' : k = .first := hk
      subst k
      have hUpper := (abs_le.mp hb).2
      have hDate : b ≤ terminal z.site S n .first + window S n := by
        rcases hKind with h | h <;> simp [Check.whenRead, h] at hUpper <;> linarith
      simp only [reduceCtorEq, and_false, ite_false]
      apply gatePart_trial_quiet C hG hS
        (record_memory_read_after_offer hKind hS hn ht (Or.inl rfl) hb) _ v
      intro p hp
      simp [hSteps, trialWriteRow] at hp
      exact Or.inl (hp ▸ hDate.trans (main_write_window_order z.site hS hn).2.2.1)
    · have hLower := (abs_le.mp hb).1
      have hDate : terminal z.site S n .second - window S n ≤ b := by
        rcases hKind with h | h <;> simp [Check.whenRead, h] at hLower <;> linarith
      simp only [hSecond, and_self, ite_true]
      apply hApply t b (trial_open_active z true hS hn ht) (trial_read_active z hS hn hb)
        hOfferGate ((main_write_window_order z.site hS hn).2.2.2.trans hDate) _ v
      intro p hp hne
      exact (hne (by simpa [hSteps] using hp)).elim
  · have hSteps : z.steps W side S n = [] := by
      rw [trial_rows_record_memory hKind]
      cases hLast : last <;> cases hs : z.second <;> simp_all
    refine ⟨LinearIsometryEquiv.refl ℂ _, fun h₁ h₂ => (hOn ⟨h₁, h₂⟩).elim,
      fun k hk b hb v => ?_⟩
    rw [ite_eq_right (fun h => hOn ⟨h.1, h.2.1⟩)]
    apply gatePart_trial_quiet C hG hS (record_memory_read_after_offer hKind hS hn ht hk hb) _ v
    intro p hp
    simp [hSteps] at hp

end QG.Scalar.Measurements.Laboratory
