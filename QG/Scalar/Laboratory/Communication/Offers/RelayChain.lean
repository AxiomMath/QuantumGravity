import QG.Scalar.Laboratory.Communication.Offers.LinkReadout
import QG.Scalar.Laboratory.Communication.Offers.StageParity
import QG.Scalar.Laboratory.Controls.LabTerminalTransfer

/-! The original ordinary press moves across each finite prefix of the
installed long action list and is decoded exactly at that station. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}
variable (E : Equipment w S n) (install : Program → State x.H)

local notation "App" => E.apparatus install

private theorem longRelay_prefix (s : Program) (hLong : s.trial = .long) :
    ∃ rest, actions (wiring App S n) s n =
      List.ofFn (fun i : Fin n => Step.transfer ((App).station i) ((App).station (i.val + 1))) ++ rest := by
  rw [actions, includeBlank]
  simp only [hLong, reduceCtorEq, or_self, ite_false]
  unfold program
  simp only [hLong, true_or, ite_true, List.append_assoc]
  exact ⟨_, rfl⟩

theorem longRelay_count (s : Program) (hLong : s.trial = .long) :
    n ≤ (actions (wiring App S n) s n).length := by
  obtain ⟨rest, h⟩ := E.longRelay_prefix install s hLong
  rw [h, List.length_append, List.length_ofFn]
  exact Nat.le_add_right _ _

/-- A transfer in the first `n` entries of the actual long action list. -/
def longRelayAction (s : Program) (hLong : s.trial = .long) (i : Fin n) : Step (StageIndex n) :=
  (actions (wiring App S n) s n)[i.val]'(i.isLt.trans_le (E.longRelay_count install s hLong))

theorem longRelayAction_eq (s : Program) (hLong : s.trial = .long) (i : Fin n) :
    E.longRelayAction install s hLong i = Step.transfer ((App).station i) ((App).station (i.val + 1)) := by
  obtain ⟨rest, h⟩ := E.longRelay_prefix install s hLong
  apply Option.some.inj
  unfold longRelayAction
  rw [← List.getElem?_eq_getElem (i.isLt.trans_le (E.longRelay_count install s hLong)), h,
    List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  simp

theorem longRelay_drive (s : Program) (hLong : s.trial = .long) (i : Fin n) :
    let g := E.longRelayAction install s hLong i
    ∃ V : Unitary x.H x.H, Function.Involutive V ∧ Canonical.Timing.does E.D V g ∧
      (StageParity.drive E.D S).generator g = (Real.pi / 2) • (1 - unitaryOp V) := by
  apply StageParity.drive_generator
  rw [E.longRelayAction_eq install s hLong i]
  exact ⟨E.station_live install i, E.station_live install (i.val + 1),
    StageLayout.station_separate i.isLt.le i.isLt (by omega)⟩

/-- Each completed prefix of the actual transfer list carries the same
ordinary occupation with the input pressed at its current station. -/
theorem longRelay_chain (s : Program) (hLong : s.trial = .long)
    (V : Fin n → Unitary x.H x.H)
    (hV : ∀ i, Canonical.Timing.does E.D (V i) (E.longRelayAction install s hLong i))
    (a : StageIndex n → ℕ) (hBlank : ∀ r ≤ n, ∀ b k, a ((App).station r b k) = 0)
    (v : E.D.rem.E) (l : Lab.Letter) (u : ℕ → x.H.E)
    (hStart : u 0 = E.D.V (pressed ((App).station 0) l a) v)
    (hNext : ∀ i : Fin n, u (i.val + 1) = V i (u i.val)) :
    ∀ r ≤ n, u r = E.D.V (pressed ((App).station r) l a) v ∧
      quantumRead ((App).station r) (pressed ((App).station r) l a) = recorded .first l := by
  intro r
  induction r with
  | zero =>
    intro hr
    exact ⟨hStart, QG.Scalar.Laboratory.labQuantumRead_pressed ((App).station 0) (E.station_live install 0) l a (hBlank 0 hr)⟩
  | succ r ih =>
    intro hr
    let i : Fin n := ⟨r, hr⟩
    have hPrev : r ≤ n := Nat.le_of_succ_le hr
    have hStep := hV i
    rw [E.longRelayAction_eq install s hLong i] at hStep
    rw [show u (r + 1) = V i (u r) from hNext i, (ih hPrev).1]
    exact QG.Scalar.Laboratory.labOrdinaryTransfer_terminal E.D (V i) ((App).station r) ((App).station (r + 1))
      (E.station_live install r) (E.station_live install (r + 1))
      (StageLayout.station_separate hPrev hr (by omega)) hStep a v (hBlank r hPrev) (hBlank (r + 1) hr) l

end QG.Scalar.Measurements.Laboratory.Equipment
