import QG.Scalar.Laboratory.Communication.Offers.MainTerminalWindows
import QG.Scalar.Laboratory.Communication.Offers.PassageMeshes

/-! Gates on the actual supplementary lists, including the two opening alternatives. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds guard_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private slotStart slotEnd relay_windows_order faces_active start_le_end writes_after_delivery from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private date_active writerHop_before_landing landing_window_order
  entry_before_writes from QG.Scalar.Laboratory.Communication.Offers.MainLanding
open private trial_stop_bounds from QG.Scalar.Laboratory.Communication.Offers.PassageMeshes

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
  {S ε : ℝ} {y : Means ι} {n : ℕ} {W : Wiring ι} {z : Check} {side : Rails ι}

private def trialHopRow (W : Wiring ι) (side : Rails ι) (z : Check) (S : ℝ) (n : ℕ) :
    Step ι × (ℝ × ℝ) :=
  (.transfer side (W.stage z.site), mainWriterHop z.site S n)

private def trialLandRow (W : Wiring ι) (z : Check) (S : ℝ) (n : ℕ) :
    Step ι × (ℝ × ℝ) :=
  (.transfer (W.stage z.site) (W.port z.site .entry), delivery z.site S n)

private def trialWriteRow (W : Wiring ι) (z : Check) (S : ℝ) (n : ℕ) (again : Bool) :
    Step ι × (ℝ × ℝ) :=
  (mainWriteStep W z.site again, gate z.site S n again)

private def trialRelayRow (W : Wiring ι) (z : Check) (S : ℝ) (n r : ℕ) :
    Step ι × (ℝ × ℝ) :=
  (.transfer (W.chain r) (W.chain (r+1)), slot z.site S n (r+1))

omit [Fintype ι] in
private theorem trial_rows_paired (h : z.port = .paired) :
    (z.steps W side S n) = [trialHopRow W side z S n, trialLandRow W z S n] ++
      (if z.site.writer then [trialWriteRow W z S n false] else []) ++
      (if z.second then [trialWriteRow W z S n true] else []) := by
  cases hw : z.site.writer <;> cases hs : z.second <;> cases hc : z.site.coherent <;>
    simp [Check.steps, h, hw, hs, hc, trialHopRow, trialLandRow, trialWriteRow, mainWriteStep,
      mainWriterHop]

omit [Fintype ι] in
private theorem trial_rows_record_memory {last : Bool}
    (h : z.port = .record last ∨ z.port = .memory last) :
    (z.steps W side S n) = if last then [] else if z.second then [trialWriteRow W z S n true] else [] := by
  rcases h with h | h <;> cases last <;> cases hs : z.second <;> cases hc : z.site.coherent <;>
    simp [Check.steps, h, hs, hc, trialWriteRow, mainWriteStep]

omit [Fintype ι] in
private theorem trial_rows_standby (h : z.port = .standby) :
    (z.steps W side S n) = List.ofFn (fun i : Fin n => trialRelayRow W z S n i.val) := by
  simp [Check.steps, h, trialRelayRow]

omit [Fintype ι] in
private theorem trial_slots_nodup (hS : 0 < S) (hn : 4 ≤ n) :
    ((z.steps W side S n).map Prod.snd).Nodup := by
  by_cases hs : z.port = .standby
  · rw [trial_rows_standby hs, List.map_ofFn, List.nodup_ofFn]
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hh := relay_windows_order z.site hS hn (Nat.succ_lt_succ hlt)
      have hh' := start_le_end (QG.Scalar.Laboratory.relay_interior z.site hS hn (by omega : 1 ≤ i.val+1) hi).1.le
      change slot z.site S n (i.val+1) = slot z.site S n (j.val+1) at h
      rw [← h] at hh
      exact ((not_lt_of_ge hh') hh).elim
    · exact heq
    · have hh := relay_windows_order z.site hS hn (Nat.succ_lt_succ hgt)
      have hh' := start_le_end (QG.Scalar.Laboratory.relay_interior z.site hS hn (by omega : 1 ≤ j.val+1) hj).1.le
      change slot z.site S n (i.val+1) = slot z.site S n (j.val+1) at h
      rw [h] at hh
      exact ((not_lt_of_ge hh') hh).elim
  · by_cases h : z.port = .paired
    · have hp := (link_bounds hS hn).1
      have hHL : mainWriterHop z.site S n ≠ delivery z.site S n := by
        intro he
        have he' := congrArg Prod.fst he
        dsimp [mainWriterHop, delivery] at he'
        linarith
      have hHW (k : Bool) : mainWriterHop z.site S n ≠ gate z.site S n k := by
        intro he
        have he' := congrArg Prod.fst he
        cases k <;> simp [mainWriterHop, gate, cell] at he' <;> linarith
      have hLW (k : Bool) : delivery z.site S n ≠ gate z.site S n k := by
        intro he
        have he' := congrArg Prod.fst he
        cases k <;> simp [delivery, gate, cell] at he' <;> linarith
      have hWW : gate z.site S n false ≠ gate z.site S n true := by
        intro he
        have he' := congrArg Prod.fst he
        simp [gate, cell] at he'
        linarith
      rw [trial_rows_paired h]
      cases hw : z.site.writer <;> cases hd : z.second <;>
        simp_all [trialHopRow, trialLandRow, trialWriteRow]
    · have he : ∃ k, z.port = .record k ∨ z.port = .memory k := by
        cases e : z.port <;> simp_all
      obtain ⟨k, he⟩ := he
      rw [trial_rows_record_memory he]
      cases k <;> cases hSecond : z.second <;> simp_all

variable (C : Canonical.Timing.Circle D S ε y ((z.steps W side S n).map Prod.fst) ((z.steps W side S n).map Prod.snd))

private theorem trialSlot_mem (i : Fin ((z.steps W side S n).map Prod.fst).length) :
    C.slot i ∈ (z.steps W side S n).map Prod.snd :=
  List.get_mem _ _

private theorem trial_slot_injective (hS : 0 < S) (hn : 4 ≤ n) :
    Function.Injective C.slot := by
  intro i j h
  have hh := (trial_slots_nodup (W := W) (side := side) (z := z) hS hn).get_inj_iff.mp h
  exact Fin.ext (congrArg (fun k : Fin ((z.steps W side S n).map Prod.snd).length => k.val) hh)

private theorem trial_row_index {row : Step ι × (ℝ × ℝ)} (hRow : row ∈ (z.steps W side S n)) :
    ∃ i : Fin ((z.steps W side S n).map Prod.fst).length,
      ((z.steps W side S n).map Prod.fst).get i = row.1 ∧ C.slot i = row.2 := by
  obtain ⟨i, hi⟩ := List.get_of_mem hRow
  have h1 : i.val < ((z.steps W side S n).map Prod.fst).length := by rw [List.length_map]; exact i.isLt
  refine ⟨⟨i.val, h1⟩, ?_, ?_⟩
  · simpa [List.get_eq_getElem] using congrArg Prod.fst hi
  · simpa [Circle.slot, List.get_eq_getElem] using congrArg Prod.snd hi

/-- No calibration gate acts on a physical interval disjoint from every
slot in the original check list. -/
theorem gatePart_trial_quiet {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (hS : 0 < S) {a b : ℝ} (hab : a ≤ b)
    (hQuiet : ∀ p ∈ (z.steps W side S n).map Prod.snd, b ≤ slotStart p ∨ slotEnd p ≤ a)
    (v : x.H.E) : G (b/S) v = G (a/S) v := by
  apply gatePart_quiet C hG (div_le_div_of_nonneg_right hab hS.le) _ v
  intro t ht i
  apply circle_rate_zero
  rcases hQuiet (C.slot i) (trialSlot_mem C i) with h | h
  · exact Or.inl ((by simpa only [mul_comm S t] using (le_div_iff₀ hS).mp ht.2 : S*t ≤ b).trans h)
  · exact Or.inr (h.trans (by simpa only [mul_comm S t] using (div_le_iff₀ hS).mp ht.1 : a ≤ S*t))

/-- The actual gate at the nominated row has one certified unitary for all
physical intervals containing its whole slot and no other active slot. -/
theorem gatePart_trial_row {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G)
    (hS : 0 < S) (hn : 4 ≤ n) {row : Step ι × (ℝ × ℝ)} (hRow : row ∈ (z.steps W side S n)) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V row.1 ∧
      ∀ a b,
        a/S ∈ Icc (-1 : ℝ) 4 → b/S ∈ Icc (-1 : ℝ) 4 →
        a ≤ slotStart row.2 → slotEnd row.2 ≤ b →
        (∀ p ∈ (z.steps W side S n).map Prod.snd, p ≠ row.2 → b ≤ slotStart p ∨ slotEnd p ≤ a) →
        ∀ v, G (b/S) v = V (G (a/S) v) := by
  obtain ⟨i, hi, hs⟩ := trial_row_index C hRow
  obtain ⟨_, _, V, hV, hVE, _⟩ := C.gates i
  rw [hi] at hV
  refine ⟨V, hV, fun a b ha hb hBefore hAfter hQuiet v => ?_⟩
  have hI : QG.Scalar.Laboratory.InteriorSlot S row.2 := QG.Scalar.Laboratory.calibration_commands_interior z W side hS hn
    (List.mem_map.mpr ⟨row, hRow, rfl⟩)
  have hRate (u : ℝ) (hu : u ∈ Icc (a/S) (b/S))
      (j : Fin ((z.steps W side S n).map Prod.fst).length) (hj : j ≠ i) : C.rate j u = 0 := by
    apply circle_rate_zero
    have hc : C.slot j ≠ row.2 := fun he => hj (trial_slot_injective C hS hn (he.trans hs.symm))
    rcases hQuiet (C.slot j) (trialSlot_mem C j) hc with h | h
    · exact Or.inl ((by simpa only [mul_comm S u] using (le_div_iff₀ hS).mp hu.2 : S*u ≤ b).trans h)
    · exact Or.inr (h.trans (by simpa only [mul_comm S u] using (div_le_iff₀ hS).mp hu.1 : a ≤ S*u))
  obtain ⟨U, _, hUE, hEq⟩ := gatePart_fullSlot C hG hS i ha hb
    (div_le_div_of_nonneg_right (hBefore.trans ((start_le_end hI.1.le).trans hAfter)) hS.le)
    (by simpa only [hs, mul_div_cancel₀ _ hS.ne'] using hBefore)
    (by simpa only [hs, mul_div_cancel₀ _ hS.ne'] using hAfter) hRate
  exact (hEq v).trans (congrArg (fun B : Op x.H => B (G (a/S) v)) (hUE.symm.trans hVE))

private theorem trial_open_active (z : Check) (direct : Bool) (hS : 0 < S) (hn : 4 ≤ n)
    {t : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) :
    t/S ∈ Icc (-1 : ℝ) 4 := by
  obtain ⟨hLo, hMid, hUp⟩ := trial_stop_bounds z direct hS hn ht
  exact date_active hS hLo (hMid.trans hUp)

private theorem trial_read_active (z : Check) (hS : 0 < S) (hn : 4 ≤ n)
    {k : Use} {b : ℝ} (hb : |b - z.whenRead S n k| ≤ window S n) :
    b/S ∈ Icc (-1 : ℝ) 4 := by
  obtain ⟨hp, hLink⟩ := link_bounds hS hn
  obtain ⟨hg, hg'⟩ := guard_bounds z.site hS
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  by_cases hStand : z.port = .standby
  · simp [Check.whenRead, hStand, window, cell] at hl hu
    exact date_active hS (by linarith) (by linarith)
  · cases k <;> simp [Check.whenRead, hStand, terminal, window, cell] at hl hu <;>
      exact date_active hS (by linarith) (by linarith)

private theorem standby_read_faces (hStand : z.port = .standby) (hLocal : z.local)
    (hS : 0 < S) (hn : 4 ≤ n) :
    slotEnd (slot z.site S n 1) ≤ z.whenRead S n .entry - window S n ∧
    ∀ r ≥ 2, z.whenRead S n .entry + window S n ≤ slotStart (slot z.site S n r) := by
  have hp := (link_bounds hS hn).1
  have hLocalStand : z.site.trial = .sender ∧ z.site.through = false := by
    simpa [hStand] using hLocal.2
  have hDelay := hLocalStand.2
  refine ⟨?_, fun r hr => ?_⟩
  · norm_num [slotEnd, slot, hDelay, Check.whenRead, hStand, window, cell]
    linarith
  · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hBound := mul_le_mul_of_nonneg_right hr' hp.le
    simp [slotStart, slot, hDelay, Check.whenRead, hStand, window, cell]
    linarith

/-- The first standby transfer acts before the direct offer or after the
transverse offer. The same certified transfer works throughout the entry window. -/
theorem gatePart_trial_standby (hStand : z.port = .standby) (hLocal : z.local)
    (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool) {t : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ V : Unitary x.H x.H, Canonical.Timing.does D V (.transfer (W.chain 0) (W.chain 1)) ∧
      (∀ v, G (t/S) v = if direct then V (G (-1) v) else G (-1) v) ∧
      ∀ b, |b - z.whenRead S n .entry| ≤ window S n → ∀ v,
        G (b/S) v = if direct then G (t/S) v else V (G (t/S) v) := by
  have hp := (link_bounds hS hn).1
  have hLocalStand : z.site.trial = .sender ∧ z.site.through = false := by
    simpa [hStand] using hLocal.2
  have hDelay := hLocalStand.2
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hStart := (trial_stop_bounds z direct hS hn ht).1
  have hBounds := standby_read_faces hStand hLocal hS hn
  have hOfferRead : t ≤ z.whenRead S n .entry - window S n := by
    cases direct <;> simp [Check.whenOffered, Check.whenRead, hStand, cell, window] at hu ⊢ <;> linarith
  have hOther (b : ℝ) (hb : b ≤ z.whenRead S n .entry + window S n)
      (p : ℝ × ℝ) (hMem : p ∈ (z.steps W side S n).map Prod.snd) (hne : p ≠ slot z.site S n 1) :
      b ≤ slotStart p := by
    rw [trial_rows_standby hStand, List.map_ofFn] at hMem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hMem
    have hne' : i.val ≠ 0 := by
      intro he
      exact hne (by simp [trialRelayRow, he])
    exact hb.trans (hBounds.2 (i.val+1) (by omega))
  have hMem : trialRelayRow W z S n 0 ∈ (z.steps W side S n) := by
    rw [trial_rows_standby hStand]
    exact List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨V, hV, hApply⟩ := gatePart_trial_row C hG hS hn hMem
  have hWindow : 0 ≤ window S n := by unfold window cell; positivity
  have hBase : (-S)/S = (-1 : ℝ) := by rw [neg_div, div_self hS.ne']
  have hBaseActive : (-S)/S ∈ Icc (-1 : ℝ) 4 := date_active hS le_rfl (by linarith)
  refine ⟨V, hV, ?_, ?_⟩
  · intro v
    cases direct
    · have hPre : t ≤ slotStart (slot z.site S n 1) := by
        norm_num [Check.whenOffered, hStand, cell] at hu
        norm_num [slotStart, slot, hDelay]
        linarith
      rw [← hBase]
      apply gatePart_trial_quiet C hG hS hStart _ v
      intro p hMem
      by_cases he : p = slot z.site S n 1
      · exact Or.inl (he ▸ hPre)
      · exact Or.inl (hOther t (by linarith) p hMem he)
    · have hPost : slotEnd (slot z.site S n 1) ≤ t := by
        norm_num [Check.whenOffered, hStand, cell] at hl
        norm_num [slotEnd, slot, hDelay]
        linarith
      simpa only [ite_true, hBase] using hApply (-S) t hBaseActive
        (trial_open_active z true hS hn ht) (QG.Scalar.Laboratory.relay_interior z.site hS hn le_rfl (by omega)).2.1.le
        hPost (fun p hm hp' => Or.inl (hOther t (by linarith) p hm hp')) v
  · intro b hb v
    obtain ⟨hbL, hbU⟩ := abs_le.mp hb
    have hEnd : slotEnd (slot z.site S n 1) ≤ b := hBounds.1.trans (by linarith)
    cases direct
    · have hPre : t ≤ slotStart (slot z.site S n 1) := by
        norm_num [Check.whenOffered, hStand, cell] at hu
        norm_num [slotStart, slot, hDelay]
        linarith
      simpa only [Bool.false_eq_true, ite_false] using hApply t b
        (trial_open_active z false hS hn ht) (trial_read_active z hS hn hb) hPre hEnd
        (fun p hm hp' => Or.inl (hOther b (by linarith) p hm hp')) v
    · have hPost : slotEnd (slot z.site S n 1) ≤ t := by
        norm_num [Check.whenOffered, hStand, cell] at hl
        norm_num [slotEnd, slot, hDelay]
        linarith
      simp only [ite_true]
      apply gatePart_trial_quiet C hG hS (by linarith) _ v
      intro p hMem
      by_cases he : p = slot z.site S n 1
      · exact Or.inr (he ▸ hPost)
      · exact Or.inl (hOther b (by linarith) p hMem he)

omit [Fintype ι] in
private theorem trial_paired_slot_cases (hPair : z.port = .paired)
    {p : ℝ × ℝ} (hp : p ∈ (z.steps W side S n).map Prod.snd) :
    p = mainWriterHop z.site S n ∨ p = delivery z.site S n ∨
      (z.site.writer = true ∧ p = gate z.site S n false) ∨
      (z.second = true ∧ p = gate z.site S n true) := by
  rw [trial_rows_paired hPair] at hp
  cases hw : z.site.writer <;> cases hs : z.second <;>
    simpa [hw, hs, trialHopRow, trialLandRow, trialWriteRow, or_assoc] using hp

/-- The paired transverse opening precedes both transfers and the direct
opening follows both. The two original actions are fixed across entry dates. -/
theorem gatePart_trial_paired (hPair : z.port = .paired)
    (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool) {t : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) :
    ∃ H V : Unitary x.H x.H,
      Canonical.Timing.does D H (.transfer side (W.stage z.site)) ∧
      Canonical.Timing.does D V (.transfer (W.stage z.site) (W.port z.site .entry)) ∧
      (∀ v, G (t/S) v = if direct then V (H (G (-1) v)) else G (-1) v) ∧
      ∀ b, |b - z.whenRead S n .entry| ≤ window S n → ∀ v,
        G (b/S) v = if direct then G (t/S) v else V (H (G (t/S) v)) := by
  have hp := (link_bounds hS hn).1
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have hStart := (trial_stop_bounds z direct hS hn ht).1
  let a := if direct then -S else t
  let hop := mainWriterHop z.site S n
  let land := delivery z.site S n
  have hHopActive := faces_active hS (QG.Scalar.Laboratory.transverse_interior z.site hS hn)
  have hLandActive := faces_active hS (QG.Scalar.Laboratory.landing_interior z.site hS hn)
  have hHL : slotEnd hop ≤ slotStart land := writerHop_before_landing z.site hS hn
  have hLandLen : slotStart land ≤ slotEnd land :=
    start_le_end (QG.Scalar.Laboratory.landing_interior z.site hS hn).1.le
  have hHopLen : slotStart hop ≤ slotEnd hop :=
    start_le_end (QG.Scalar.Laboratory.transverse_interior z.site hS hn).1.le
  have hA : a ≤ slotStart hop := by
    cases direct
    · simp [Check.whenOffered, hPair, cell] at hu
      dsimp [a, hop, slotStart, mainWriterHop]
      linarith
    · exact (QG.Scalar.Laboratory.transverse_interior z.site hS hn).2.1.le
  have hAA : a/S ∈ Icc (-1 : ℝ) 4 := by
    cases direct
    · exact trial_open_active z false hS hn ht
    · simpa [a] using date_active hS (a := -S) le_rfl (by linarith)
  obtain ⟨H, hH, hHop⟩ := gatePart_trial_row C hG hS hn
    (row := trialHopRow W side z S n) (by rw [trial_rows_paired hPair]; simp)
  obtain ⟨V, hV, hLand⟩ := gatePart_trial_row C hG hS hn
    (row := trialLandRow W z S n) (by rw [trial_rows_paired hPair]; simp)
  have hHopEq (v : x.H.E) : G (slotEnd hop/S) v = H (G (a/S) v) := by
    apply hHop a (slotEnd hop) hAA hHopActive.2 hA le_rfl _ v
    intro p hm hq
    rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (hq rfl).elim
    · exact Or.inl hHL
    · exact Or.inl (hHL.trans (hLandLen.trans (writes_after_delivery z.site hS hn false)))
    · exact Or.inl (hHL.trans (hLandLen.trans (writes_after_delivery z.site hS hn true)))
  have hLandEq (v : x.H.E) : G (slotEnd land/S) v = V (H (G (a/S) v)) := by
    rw [← hHopEq v]
    apply hLand (slotEnd hop) (slotEnd land) hHopActive.2 hLandActive.2 hHL le_rfl _ v
    intro p hm hq
    rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr le_rfl
    · exact (hq rfl).elim
    · exact Or.inl (writes_after_delivery z.site hS hn false)
    · exact Or.inl (writes_after_delivery z.site hS hn true)
  have hEntryQuiet (b : ℝ) (hLo : slotEnd land ≤ b)
      (hHi : b ≤ terminal z.site S n .entry + window S n) (v : x.H.E) :
      G (b/S) v = G (slotEnd land/S) v := by
    apply gatePart_trial_quiet C hG hS hLo _ v
    intro p hm
    rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr (hHL.trans hLandLen)
    · exact Or.inr le_rfl
    · exact Or.inl (hHi.trans (entry_before_writes z.site hS hn false))
    · exact Or.inl (hHi.trans (entry_before_writes z.site hS hn true))
  have hBase : (-S)/S = (-1 : ℝ) := by rw [neg_div, div_self hS.ne']
  have hDirectDate (hd : direct = true) :
      slotEnd land ≤ t ∧ t ≤ terminal z.site S n .entry + window S n := by
    simp [Check.whenOffered, hPair, hd, cell] at hl hu
    dsimp [land, slotEnd, delivery, terminal, window, cell]
    constructor <;> linarith
  refine ⟨H, V, hH, hV, ?_, ?_⟩
  · intro v
    cases direct
    · rw [← hBase]
      simp only [Bool.false_eq_true, ite_false]
      apply gatePart_trial_quiet C hG hS hStart _ v
      intro p hm
      left
      rcases trial_paired_slot_cases hPair hm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hA
      · exact hA.trans (hHopLen.trans hHL)
      · exact hA.trans (hHopLen.trans (hHL.trans (hLandLen.trans
          (writes_after_delivery z.site hS hn false))))
      · exact hA.trans (hHopLen.trans (hHL.trans (hLandLen.trans
          (writes_after_delivery z.site hS hn true))))
    · obtain ⟨hLo, hHi⟩ := hDirectDate rfl
      simpa only [a, ite_true, hBase] using (hEntryQuiet t hLo hHi v).trans (hLandEq v)
  · intro b hb v
    obtain ⟨hbL, hbU⟩ := abs_le.mp hb
    simp only [Check.whenRead, hPair, reduceCtorEq, ite_false] at hbL hbU
    have hRead := hEntryQuiet b ((landing_window_order z.site hS hn).1.trans (by linarith))
      (by linarith) v
    cases direct
    · simpa only [a, Bool.false_eq_true, ite_false] using hRead.trans (hLandEq v)
    · obtain ⟨hLo, hHi⟩ := hDirectDate rfl
      simpa only [ite_true] using hRead.trans (hEntryQuiet t hLo hHi v).symm

/-- Direct record and memory offers have no earlier gate on their own trial preset. -/
theorem gatePart_trial_record_memory_opening {last direct : Bool}
    (hKind : z.port = .record last ∨ z.port = .memory last) (hAlt : z.alternative direct)
    (hS : 0 < S) (hn : 4 ≤ n) {t : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (v : x.H.E) :
    G (t/S) v = G (-1) v := by
  have hTrue : direct = true := by rcases hKind with h | h <;> simpa [Check.alternative, h] using hAlt
  have hStart := (trial_stop_bounds z true hS hn (by simpa [hTrue] using ht)).1
  have hp := (link_bounds hS hn).1
  rw [show (-1 : ℝ) = (-S)/S by rw [neg_div, div_self hS.ne']]
  apply gatePart_trial_quiet C hG hS hStart _ v
  intro p hm
  rw [trial_rows_record_memory hKind] at hm
  cases last
  · by_cases hs : z.second = true
    · simp [hs, trialWriteRow] at hm
      rw [hm]
      left
      have hu := (abs_le.mp ht).2
      rcases hKind with h | h <;> simp [Check.whenOffered, h, slotStart, gate, cell] at hu ⊢ <;>
        linarith
    · simp [hs] at hm
  · simp at hm

end QG.Scalar.Measurements.Laboratory
