import QG.Scalar.Laboratory.Communication.Offers.PressedLanding
import QG.Scalar.Laboratory.Controls.LabTerminalClassical

/-! Dated ordinary columns for the original coherent and detected main reads. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private main_read_span from QG.Scalar.Laboratory.Communication.Offers.MainTerminalWindows
open private held_transfer_disjoint held_port_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay
open private port_transfer_separated from QG.Scalar.Laboratory.Communication.Offers.StageActions
open private ordinaryWordMap wordCoefficient classicalTerminalOccupation ordinaryTerminal_basis
  from QG.Scalar.Laboratory.Controls.LabTerminalClassical

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}

variable (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))

/-- All three read windows with no writer keep the common blank and the
coherent letter on its entry or holding rail. -/
theorem gatePart_pressed_reads_disabled (hw : s.writer = false)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {k : Use} {a : ℝ} (ha : |a - terminal s S n k| ≤ window S n)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (a/S) (D.V b v) = D.V b v ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) = D.V (pressed (mainEntryInput s n) l b) v := by
  let e := terminal s S n .entry - window S n
  have hEntry : |e - terminal s S n .entry| ≤ window S n := by
    have hNonneg : 0 ≤ window S n := by unfold window cell link; positivity
    simp [e, abs_of_nonneg hNonneg]
  obtain ⟨hLo, hHi⟩ := main_read_span s hS hn ha
  rw [gatePart_main_reads_disabled C hw hS hn hd (a := e) hLo le_rfl hHi hG,
    gatePart_main_reads_disabled C hw hS hn hd (a := e) hLo le_rfl hHi hG]
  exact gatePart_pressed_entry C hS hn hd ht hG hInit hEntry hBlank v l

/-- An enabled coherent read uses the actual port of its stage whenever
the signal arrives. The early delayed signal keeps its holding rail. -/
def mainCoherentReadInput (s : Program) (n : ℕ) (k : Use) : Rails (StageIndex n) :=
  if reached s then (StageLayout.wiring n).port s k else StageLayout.station (n/4)

private theorem pressed_port_transfer (V : Unitary x.H x.H) {p q : Use} (hpq : p ≠ q)
    (hV : Canonical.Timing.does D V (.transfer ((StageLayout.wiring n).port s p) ((StageLayout.wiring n).port s q)))
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    V (D.V b v) = D.V b v ∧
    V (D.V (pressed (mainCoherentReadInput s n p) l b) v) =
      D.V (pressed (mainCoherentReadInput s n q) l b) v := by
  have hSep := (port_transfer_separated (n := n) s hpq).2.2
  have hVac := gateTransfer_vacant V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
    hSep hV b (hBlank.port s p) (hBlank.port s q) v
  refine ⟨hVac, ?_⟩
  by_cases hr : reached s = true
  · simp only [mainCoherentReadInput, hr, ite_true]
    exact (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
      hSep hV b v (hBlank.port s p) (hBlank.port s q) l).1
  · simp only [mainCoherentReadInput, ite_eq_right hr]
    have hDis : Disjoint (gateSlots (.transfer ((StageLayout.wiring n).port s p) ((StageLayout.wiring n).port s q)))
        (range (Function.uncurry (StageLayout.station (n := n) (n/4)))) :=
      held_transfer_disjoint _ _ _ (held_port_disjoint _ _) (held_port_disjoint _ _)
    let P := QG.Scalar.Laboratory.labPressedWriter D.toColumns (StageLayout.station (n/4))
      (StageLayout.station_live (n/4)) l
    have hComm := pressedWriter_does_commute D _ (StageLayout.station_live (n/4)) l hV hDis
    have h := DFunLike.congr_fun hComm.eq (D.V b v)
    change V (P (D.V b v)) = P (V (D.V b v)) at h
    rw [hVac] at h
    simpa only [P, QG.Scalar.Laboratory.labPressedWriter_apply] using h

/-- Enabled coherent writers transfer the pressed letter through the
first and second nominal read windows using exactly their assigned rails. -/
theorem gatePart_pressed_reads_coherent (hw : s.writer = true) (hc : s.coherent = true)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter)
    {k : Use} {a : ℝ} (ha : |a - terminal s S n k| ≤ window S n) :
    G (a/S) (D.V b v) = D.V b v ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
      D.V (pressed (mainCoherentReadInput s n k) l b) v := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hFirst, hSecond⟩ := gatePart_main_reads_enabled C hw hS hn hd hG
  have hV₁' : Canonical.Timing.does D V₁ (.transfer ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).port s .first)) := by
    simpa [mainWriteStep, hc] using hV₁
  have hV₂' : Canonical.Timing.does D V₂ (.transfer ((StageLayout.wiring n).port s .first) ((StageLayout.wiring n).port s .second)) := by
    simpa [mainWriteStep, hc] using hV₂
  have hCenter (k : Use) : |terminal s S n k - terminal s S n k| ≤ window S n := by
    rw [sub_self, abs_zero]
    unfold window cell link
    positivity
  have hEntry (a : ℝ) (ha : |a - terminal s S n .entry| ≤ window S n) :
      G (a/S) (D.V b v) = D.V b v ∧
      G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
        D.V (pressed (mainCoherentReadInput s n .entry) l b) v :=
    gatePart_pressed_entry C hS hn hd ht hG hInit ha hBlank v l
  have hReadFirst (a : ℝ) (ha : |a - terminal s S n .first| ≤ window S n) :
      G (a/S) (D.V b v) = D.V b v ∧
      G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
        D.V (pressed (mainCoherentReadInput s n .first) l b) v := by
    obtain ⟨hB, hP⟩ := hEntry _ (hCenter .entry)
    have hm := hFirst (terminal s S n .entry) a (hCenter .entry) ha
    rw [hm, hm, hB, hP]
    exact pressed_port_transfer V₁ (by decide) hV₁' hBlank v l
  cases k
  · exact hEntry a ha
  · exact hReadFirst a ha
  · obtain ⟨hB, hP⟩ := hReadFirst _ (hCenter .first)
    have hm := hSecond (terminal s S n .first) a (hCenter .first) ha
    rw [hm, hm, hB, hP]
    exact pressed_port_transfer V₂ (by decide) hV₂' hBlank v l

/-- The detector and copy are the two certified gates of the actual
classical schedule, uniformly for the bare and pressed columns, all
three measurement dates, all four sources, and both terminal uses. -/
theorem gatePart_pressed_reads_classical (hw : s.writer = true) (hc : s.coherent = false)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u) :
    ∃ V₁ V₂ : Unitary x.H x.H,
      Canonical.Timing.does D V₁ (.detect s.basis ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).memories s)) ∧
      Canonical.Timing.does D V₂ (.copy ((StageLayout.wiring n).memories s)) ∧
      ∀ (second : Bool) (a : ℝ), |a - terminal s S n (if second then .second else .first)| ≤ window S n →
      ∀ b : StageIndex n → ℕ, MainRailVacant b → ∀ (v : D.rem.E) (l : Lab.Letter),
        G (a/S) (D.V b v) = QG.Scalar.Laboratory.labTerminalClassicalEvolution V₁ V₂ second (D.V b v) ∧
        G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
          QG.Scalar.Laboratory.labTerminalClassicalEvolution V₁ V₂ second (D.V (pressed (mainEntryInput s n) l b) v) := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hFirst, hSecond⟩ := gatePart_main_reads_enabled C hw hS hn hd hG
  refine ⟨V₁, V₂, ?_, ?_, fun second a ha b hBlank v l => ?_⟩
  · simpa [mainWriteStep, hc] using hV₁
  · simpa [mainWriteStep, hc] using hV₂
  · have hCenter (k : Use) : |terminal s S n k - terminal s S n k| ≤ window S n := by
      rw [sub_self, abs_zero]
      unfold window cell link
      positivity
    have hAction (u : x.H.E) : G (a/S) u =
        QG.Scalar.Laboratory.labTerminalClassicalEvolution V₁ V₂ second (G (terminal s S n .entry/S) u) := by
      cases second
      · exact hFirst (terminal s S n .entry) a (hCenter .entry) ha u
      · change G (a/S) u = V₂ (V₁ (G (terminal s S n .entry/S) u))
        exact (hSecond (terminal s S n .first) a (hCenter .first) ha u).trans
          (congrArg V₂ (hFirst (terminal s S n .entry) (terminal s S n .first) (hCenter .entry)
            (hCenter .first) u))
    obtain ⟨hB, hP⟩ := gatePart_pressed_entry C hS hn hd ht hG hInit (hCenter .entry) hBlank v l
    rw [hAction, hAction, hB, hP]
    exact ⟨rfl, rfl⟩

/-- At either detected terminal date a reached basis word gives the
original LabTerminalClassical occupation expansion on the same vacant
blank. The first term records the detector word, and the second uses
the actual copied occupation. -/
theorem gatePart_pressed_classical_basis (hw : s.writer = true) (hc : s.coherent = false)
    (hr : reached s = true) (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (second : Bool) {a : ℝ} (ha : |a - terminal s S n (if second then .second else .first)| ≤ window S n)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b)
    (hReady : ∀ k j, ScalarModel.Lab.ready ((StageLayout.wiring n).memories s k j) b)
    (v : D.rem.E) (l : Lab.Letter) :
    G (a/S) (∑ r, wordCoefficient s l r • D.V (pressed ((StageLayout.wiring n).origin s) r b) v) =
      ∑ r, wordCoefficient s l r •
        D.V (classicalTerminalOccupation ((StageLayout.wiring n).memories s) second l (pressed ((StageLayout.wiring n).port s .entry) r b)) v := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hDates⟩ := gatePart_pressed_reads_classical C hw hc hS hn hd ht hG hInit
  have hLive : live ((StageLayout.wiring n).port s .entry) := (StageLayout.joins s).2.1 .entry
  have hDis := (StageLayout.joins (n := n) s).2.2.2.1 .entry
  have hExpansion := ordinaryTerminal_basis D ((StageLayout.wiring n).port s .entry) hLive
    ((StageLayout.wiring n).memories s) hDis s V₁ V₂ hV₁ second (fun _ => hV₂) b
    ⟨hBlank.port s .entry, hReady⟩ l v
  rw [← hExpansion]
  simp only [ordinaryWordMap, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [(hDates second a ha b hBlank v r).2, mainEntryInput, ite_eq_left hr]
  exact congrArg (fun z : x.H.E => wordCoefficient s l r • QG.Scalar.Laboratory.labTerminalClassicalEvolution V₁ V₂ second z)
    (QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns ((StageLayout.wiring n).port s .entry) hLive r b v).symm

end QG.Scalar.Measurements.Laboratory
