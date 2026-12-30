import QG.Scalar.Laboratory.Communication.Offers.MainTerminalWindows
import QG.Scalar.Laboratory.Communication.Offers.RelayChain
import QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory

/-! Pressed and vacant ordinary columns at the original long relay cuts. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing
open private slotStart slotEnd completedRelayCount_bounds remaining_relays_after_read
  start_le_end from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}

variable (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))

/-- The ordinary pressed writer on the literal rails of an installed station. -/
def relayPressedWriter (D : Ordinary A) (r : ℕ) (l : Lab.Letter) : Iso x.H x.H :=
  QG.Scalar.Laboratory.labPressedWriter D.toColumns (StageLayout.station r) (StageLayout.station_live r) l

/-- Exactly the interval quantified by the station readout clause of
`LinkChecks`, including its original nominal second-read endpoint. -/
def relayLinkInterval (s : Program) (S : ℝ) (n : ℕ) (t : ℝ) (r : ℕ) : Set ℝ :=
  Icc (longRelayCut s S n t r)
    (min (if r = n then slotStart (delivery s S n) else slotStart (slot s S n (r+1)))
      (terminal s S n .second))

private theorem relay_exchange_zero (I J : OnePair (StageIndex n)) : exchangeOne I J 0 = 0 := by
  funext i
  simp [exchangeOne, code, exchangeBit]

/-- The same gate history transports the pressed column at every completed
relay and preserves the entire all-zero occupation column at those cuts. -/
theorem gatePart_pressed_relay_cut (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {t : ℝ}
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (r : ℕ) (hr : r ≤ completedRelayCount s n) (v : D.rem.E) (l : Lab.Letter) :
    G (longRelayCut s S n t r / S) (D.V 0 v) = D.V 0 v ∧
      G (longRelayCut s S n t r / S) (relayPressedWriter D 0 l (D.V 0 v)) =
        relayPressedWriter D r l (D.V 0 v) := by
  obtain ⟨V, hV, hNext, _⟩ := gatePart_longRelayPrefix C hLong hS hn hd ht hG
  have hCount := (completedRelayCount_bounds (s := s) hn).2
  induction r with
  | zero =>
    simp [longRelayCut, hInit]
  | succ r ih =>
    have hPrev := ih (Nat.le_of_succ_le hr)
    let i : Fin n := ⟨r, hr.trans hCount⟩
    have hStep : Canonical.Timing.does D (V i)
        (.transfer (StageLayout.station r) (StageLayout.station (r+1))) := hV i
    have hMove (u : x.H.E) :
        G (longRelayCut s S n t (r+1)/S) u =
          V i (G (longRelayCut s S n t r / S) u) :=
      hNext i hr u
    constructor
    · rw [hMove, hPrev.1, hStep, relay_exchange_zero, relay_exchange_zero]
    · rw [hMove, hPrev.2]
      simp only [relayPressedWriter, QG.Scalar.Laboratory.labPressedWriter_apply]
      exact (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D (V i) (StageLayout.station r)
        (StageLayout.station (r+1)) (StageLayout.station_live r) (StageLayout.station_live (r+1))
        (StageLayout.station_separate i.isLt.le i.isLt (by omega)) hStep 0 v
        (fun _ _ => rfl) (fun _ _ => rfl) l).1

/-- An original station date can occur only after a relay already
completed by that program's terminal read. -/
theorem relayLinkInterval_completed (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {r : ℕ} (hr : r ∈ Finset.range (n+1)) {t a : ℝ}
    (ha : a ∈ relayLinkInterval s S n t r) : r ≤ completedRelayCount s n := by
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  by_contra! he
  have hp := (link_bounds hS hn).1
  have hLate := remaining_relays_after_read hLong hS hn hd he hrn
  have hW : 0 ≤ window S n := by unfold window cell; positivity
  have hPos : 1 ≤ r := by omega
  have hWidth := (QG.Scalar.Laboratory.relay_interior s hS hn hPos hrn).1
  have hL := ha.1
  rw [longRelayCut, ite_eq_right (by omega)] at hL
  have hR := ha.2.trans (min_le_right ..)
  exact (not_lt_of_ge (((start_le_end hWidth.le).trans hL).trans (by linarith))) hLate

/-- Station read columns on the quiet part of a long relay interval.
The early delayed continuation beyond landing is handled separately. -/
theorem gatePart_pressed_link_quiet (hLong : s.trial = .long)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n) {t : ℝ}
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {r : ℕ} (hr : r ∈ Finset.range (n+1)) {a : ℝ}
    (ha : a ∈ relayLinkInterval s S n t r)
    (hStop : r = completedRelayCount s n → a ≤ slotStart (delivery s S n))
    (v : D.rem.E) (l : Lab.Letter) :
    G (a/S) (D.V 0 v) = D.V 0 v ∧
      G (a/S) (relayPressedWriter D 0 l (D.V 0 v)) =
        relayPressedWriter D r l (G (a/S) (D.V 0 v)) := by
  have hrc := relayLinkInterval_completed hLong hS hn hd hr ha
  have hCount := (completedRelayCount_bounds (s := s) hn).2
  have hRight : a ≤ min
      (if r < completedRelayCount s n then slotStart (slot s S n (r+1))
        else slotStart (delivery s S n))
      (terminal s S n .second + window S n) := by
    refine le_min ?_ ((ha.2.trans (min_le_right ..)).trans ?_)
    · rcases lt_or_eq_of_le hrc with hlt | he
      · have hn' : r ≠ n := by omega
        have hHi := ha.2.trans (min_le_left ..)
        simpa [hlt, hn'] using hHi
      · simpa [he] using hStop he
    · have := (link_bounds hS hn).1
      unfold window cell
      linarith
  have hQuiet := gatePart_longRelayQuiet C hLong hS hn hd hrc ha.1 hRight hG
  obtain ⟨hZero, hPress⟩ := gatePart_pressed_relay_cut C hLong hS hn hd ht hG hInit r hrc v l
  rw [hQuiet (D.V 0 v), hZero, hQuiet (relayPressedWriter D 0 l (D.V 0 v)), hPress]
  exact ⟨rfl, rfl⟩

end QG.Scalar.Measurements.Laboratory
