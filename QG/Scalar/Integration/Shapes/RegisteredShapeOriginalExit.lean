import QG.Scalar.Integration.Shapes.RegisteredShapeExteriorWalk
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedDatedExit

/-! The terminal-band date projections on the original stationary walk. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.OriginalWalk

open QG.Scalar.Microscopic
open private terminalLine_le from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBands

set_option autoImplicit false
set_option maxHeartbeats 840000

section Exterior

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s}
  {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
  {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
  (G : StationaryContactData d) (M : Allocation d)
  (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
  (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ j > 0, Tendsto (fun k : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G M F) j ^ k‖) atTop (𝓝 0))

/-- Read the exact exterior terminal lines over the full cubic date aperture. -/
def dated (gap : PhysicalStationaryOpening.DatedExitBandGap d)
    (hlog : 1 ≤ Real.log s.2.1) :
    Exit (exterior (m := m) (L := L) G M Z E clearance decay) := by
  let bands := StationaryExterior.exitBands G M E Z.lengthPositive Z gap
  let basis := TerminalBand.basis (c := c) (d := d) (lines := bands.lines) H G.spacing_pos
    (fun i hi => (terminalLine_le G M E ((bands.exactLines i).mp hi)).1)
  have hn : 0 < terminalSize d := by
    unfold terminalSize
    have hA : 0 < d.A := by linarith only [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
    have hC : 0 < d.C := zero_lt_one.trans d.allowed.2.2.2.2.2.2.1
    have hl : 0 < Real.log s.2.1 := zero_lt_one.trans_le hlog
    exact Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (by positivity))
  exact
    { Z := TerminalBand.read basis (terminalSize d) ⌊r s.1 ^ 3⌋₊
      resolve := TerminalBand.read_resolve basis _ _
      dates := fun a ha => TerminalBand.read_outside basis _ _ _
        ((Nat.floor_lt (show 0 ≤ r s.1 ^ 3 by unfold r; positivity)).mpr ha)
      bands := bands
      decode := fun a ha v => TerminalBand.read_decode bands basis hn (Nat.le_floor ha) v }

end Exterior

/-- The original read is the canonical opening's dated projection, with the
same lines, basis and date aperture. -/
theorem dated_Z_eq_openingDatedExit
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies)
    (copy : Fin copies) (l : charts.Late)
    (E : PhysicalStationaryOpening.Inputs B l.val.val)
    (gap : PhysicalStationaryOpening.DatedExitBandGap E.d)
    (hslots : (PhysicalStationaryOpening.opening charts copy l E).noSlots ≤
      ⌊r l.val.val.1 ^ 3⌋₊ + 1) :
    (dated (m := Canonical.BH.IdleLaw.entry E.d B) (L := E.entrance.frames)
      E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay
      gap E.terminal.logMass).Z =
    (PhysicalStationaryOpening.openingDatedExit charts copy l E
      (PhysicalStationaryOpening.openingExitBands charts copy l E gap) hslots).Z := rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.OriginalWalk
