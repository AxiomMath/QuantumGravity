import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandGap
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitRead
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison

/-! The terminal-band read of the actual exterior-completed opening,
and transfer of a finite extracted prefix through its strong exit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Exit Live entry)
open private visitEmpty_adjoint_coord from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {copies : ℕ} (D : PhysicalShapeDyads.Family B copies)
  (q : Fin copies) (l : D.Late) (E : Inputs B l.val.val)

private abbrev P := opening D q l E

/-- Use the literal terminal lines of the selected comparison gate. -/
def openingExitBands
    (hgap : let s := l.val.val; let d := E.d
      max (d.high / s.2.1 + spacing s/2) ((1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s) <
        (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) / (terminalSize d / 2 : ℕ) - spacing s)
          - spacing s/2) :
    ExitBands.Data (P D q l E).gates (P D q l E).ports :=
  StationaryExterior.exitBands E.contact E.allocation E.exterior E.partnerDesign.lengthPositive E.partnerDesign hgap

/-- Every live opening with the selected terminal has positive terminal
occupation. This makes its dates mutually exclusive. -/
theorem openingTerminalSize_pos : 0 < terminalSize E.d := by
  unfold terminalSize
  have hA : 0 < E.d.A := by
    linarith only [E.d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hC : 0 < E.d.C := zero_lt_one.trans E.d.allowed.2.2.2.2.2.2.1
  have hl : 0 < Real.log l.val.val.2.1 := zero_lt_one.trans_le E.terminal.logMass
  exact Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (by positivity))

/-- The registered finite extraction on the selected gate differs from
the actual strong exit by the canonical live terminal residual. -/
theorem openingFiniteExit_error (j : Fin (dimension E.d (entry E.d B))) :
    let M := P D q l E
    let v := M.walk.body M.initial j x.o
    ‖M.walk.out v - visitExitAt M.walk.U M.walk.S M.walk.empty M.noSlots v‖ ≤
      r l.val.val.1 ^ (-Real.log (Real.log (r l.val.val.1))) := by
  let M := P D q l E
  let v := M.walk.body M.initial j x.o
  let n := M.noSlots
  change ‖M.walk.out v - visitExitAt M.walk.U M.walk.S M.walk.empty n v‖ ≤ _
  have hfree (k : ℕ) :
      M.walk.U^[k] (M.walk.empty (M.walk.empty.toContinuousLinearMap.adjoint (M.walk.U^[n] v))) =
        M.walk.empty (M.walk.S^[k] (M.walk.empty.toContinuousLinearMap.adjoint (M.walk.U^[n] v))) := by
    let g := M.gates
    let Y := visitStep x B.H E.d E.contact.spacing_pos g
    let W := visitFree E.d x
    let A := visitEmpty E.d x.H
    let u := A.toContinuousLinearMap.adjoint (Y^[n] v)
    change Y^[k] (A u) = A (W^[k] u)
    have hv : v ∈ visitBodySpace x B.H E.d (1 ≤ ·) :=
      StationaryFirstArrival.initial_past x B.H (entry E.d B) j
    have hs := visitStep_iterate_support x B.H E.d E.contact.spacing_pos g 1 n hv
    have he : min (1 + (n : ℤ)) 1 = 1 := min_eq_right (by omega)
    rw [he] at hs
    apply visitStep_empty_iterate x B.H E.d E.contact.spacing_pos g _ k
    unfold u A
    rw [visitEmpty_adjoint_coord]
    exact hs _
  exact (visitExitAt_error_le M.walk.U M.walk.S M.walk.empty M.walk.out v n
    ((M.walk.exitWave v).congr (fun k => (visitExitAt_apply _ _ _ k v).symm)) hfree).trans
      (M.terminal j n le_rfl)

variable (X : ExitBands.Data (P D q l E).gates (P D q l E).ports)
  (C : TerminalBand.Basis c E.d X.lines B.H)

private abbrev maxDate := ⌊r l.val.val.1 ^ 3⌋₊

/-- Assemble the canonical exit on the same opening. The only remaining
dynamical input is coverage of the literal finite extracted prefix by
the successful date projections. -/
def openingExit
    (hprefix : ∀ j : Fin (dimension E.d (entry E.d B)),
      let M := P D q l E
      let v := M.walk.body M.initial j x.o
      TerminalBand.read C (terminalSize E.d) (maxDate D l) none
        (visitExitAt M.walk.U M.walk.S M.walk.empty M.noSlots v) = 0) :
    Exit (P D q l E) where
  Z := TerminalBand.read C (terminalSize E.d) (maxDate D l)
  resolve := TerminalBand.read_resolve C _ _
  dates a ha := TerminalBand.read_outside C _ _ _
    ((Nat.floor_lt (show 0 ≤ r l.val.val.1 ^ 3 by unfold r; positivity)).mpr ha)
  bands := X
  decode a ha v := TerminalBand.read_decode X C (openingTerminalSize_pos D l E) (Nat.le_floor ha) v
  success j := by
    let M := P D q l E
    let v := M.walk.body M.initial j x.o
    let Z := TerminalBand.read (x := x) C (terminalSize E.d) (maxDate D l) none
    change ‖Z (M.walk.out v)‖ ≤ _
    have hz : Z (visitExitAt M.walk.U M.walk.S M.walk.empty M.noSlots v) = 0 := hprefix j
    rw [← sub_zero (Z (M.walk.out v)), ← hz, ← map_sub]
    have hZ := (TerminalBand.read_resolve (x := x) C (terminalSize E.d) (maxDate D l)).1 none
    have hp : IsStarProjection Z := ⟨hZ.2,hZ.1⟩
    let e := M.walk.out v - visitExitAt M.walk.U M.walk.S M.walk.empty M.noSlots v
    have hmul := mul_le_mul_of_nonneg_right hp.norm_le (norm_nonneg e)
    exact ((Z.le_opNorm e).trans (by simpa only [one_mul] using hmul)).trans
      (openingFiniteExit_error D q l E j)

end QG.Scalar.Microscopic.PhysicalStationaryOpening
