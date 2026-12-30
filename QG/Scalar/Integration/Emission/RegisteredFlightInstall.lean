import QG.Scalar.Integration.Emission.RegisteredFlightBase
import QG.Scalar.Integration.Placement.RegisteredCutPortIdentity

/-! Install the original flight contact and partner ports on the matching restricted chart. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (entry)
open Canonical.PartnerPorts (bandScale)
open QG.Scalar.Microscopic (LivePartnerLayout StationaryPartnerDesign physicalPartnerFrame physicalPartnerPorts)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (ReadyContact StageDesign openingPorts partnerFrame)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open private ports_at_cut from QG.Scalar.Integration.Placement.RegisteredCutPortIdentity
open RawCopies (initialIndex)
open RegisteredClockBlocks (LineFlights)
open ShapeGrid (elementaryPorts)

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

section Ready

variable {c : Constants} {x₀ x : Realized c} {w : ScalarModel.Field x} {f : Factors x}
    {J : ℝ} {barrier : Barrier} {sys : Canonical.BH.System w f J barrier}
    {P : LineFlights x₀ sys.clock.s} {t : P.Live} {L : LivePartnerLayout sys.clock.s t.val}
    {k : ℕ} {D : StageDesign}

/-- The rounded entry index uses the same stopped price and the same mesh. -/
theorem flight_initialIndex_eq_entry {s : IdleLaw.Setting} (d : Mesh s)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    initialIndex d P.stopped = entry d sys := by
  rw [price]
  rfl

private theorem flight_openingDesign (Q : FlightBase P t L k D)
    (hH : P.H = sys.H) (hF : P.F = barrier) :
    StationaryPartnerDesign (openingPorts (d := D.mesh L k) sys L rfl) := by
  let designAt (H : Harmonics) (B : Barrier) : Prop :=
    StationaryPartnerDesign (physicalPartnerPorts x₀ H B (D.mesh L k) L.integers
      (by decide : (0 : ℕ) < 6) L.codeBound L.scales
      (physicalPartnerFrame frameHaar_uniform H) frameHaar_uniform rfl)
  have h : designAt sys.H barrier := (congrArg₂ designAt hH hF).mp Q.design
  exact ⟨h.lengthPositive, h.ordinaryPorts, h.partnerLower, h.partnerUpper,
    h.crossingLow, h.crossingHigh, h.realPacket⟩

private theorem flight_openingClearance (Q : FlightBase P t L k D) :
    3 * ((openingPorts (d := D.mesh L k) sys L rfl).C * bandScale t.val) +
      (7/2 : ℝ) * spacing t.val ≤ threshold t.val := by
  have hflight : (flightPorts P t L k D).C = QG.Scalar.Microscopic.partnerPortWindowConstant 6 := rfl
  have hopening : (openingPorts (d := D.mesh L k) sys L rfl).C =
      QG.Scalar.Microscopic.partnerPortWindowConstant 6 := rfl
  let clears (C : ℝ) := 3 * (C * bandScale t.val) + (7/2 : ℝ) * spacing t.val ≤ threshold t.val
  exact (congrArg clears (hflight.trans hopening.symm)).mp Q.clearance

private theorem flight_entry_bounds (Q : FlightBase P t L k D)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    mass t.val (entry (D.mesh L k) sys) ∈ Icc ((D.mesh L k).x₀ * t.val.2.1) (2 * t.val.2.1) ∧
      threshold t.val < mass t.val (entry (D.mesh L k) sys) := by
  let bounds (i : ℕ) := mass t.val i ∈ Icc ((D.mesh L k).x₀ * t.val.2.1) (2 * t.val.2.1) ∧
    threshold t.val < mass t.val i
  exact (congrArg bounds (flight_initialIndex_eq_entry (D.mesh L k) price)).mp
    ⟨Q.entryBand, Q.entryHigh⟩

/-- Install the ready contact using the original base, allocation and exterior margins. -/
def FlightBase.asReady (Q : FlightBase P t L k D) (hH : P.H = sys.H) (hF : P.F = barrier)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys) :
    ReadyContact sys (D.mesh L k) L rfl where
  base := Q.base
  allocation := Q.allocation
  exterior := Q.exterior
  design := flight_openingDesign Q hH hF
  clearance := flight_openingClearance (sys := sys) Q
  radiates := fun m hm =>
    (congrArg (fun B => ∃ i, QG.Scalar.Microscopic.ordinaryVacuumResidual Q.allocation B m i < 1) hF).mp
      (Q.radiates m hm)
  trace := fun G m hm =>
    (congrArg (fun B => traceLaw (QG.Scalar.Microscopic.stationaryGates G Q.allocation B) m
      (Real.exp (-length₂ t.val / (D.mesh L k).C))) hF).mp (Q.trace G m hm)
  entryBand := (flight_entry_bounds Q price).1
  entryHigh := (flight_entry_bounds Q price).2
  separation := Q.separation

variable (Q : FlightBase P t L k D) (hH : P.H = sys.H) (hF : P.F = barrier)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)

theorem FlightBase.asReady_base : (Q.asReady hH hF price).base = Q.base := rfl

theorem FlightBase.asReady_allocation : (Q.asReady hH hF price).allocation = Q.allocation := rfl

theorem FlightBase.asReady_exterior : (Q.asReady hH hF price).exterior = Q.exterior := rfl

end Ready

section Cut

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X₀" => (elementaryInputs c).witness

variable {w : ScalarModel.Field (ChartRestriction.cut (finalCut F plan o) hs hr)}
    {f : Factors (ChartRestriction.cut (finalCut F plan o) hs hr)} {J : ℝ} {barrier : Barrier}
    {sys : Canonical.BH.System w f J barrier}

/-- Matching harmonics and barrier preserve the physical ports when read on the elementary witness. -/
theorem flightPorts_atCut (P : LineFlights X₀ sys.clock.s) (t : P.Live)
    (L : LivePartnerLayout sys.clock.s t.val) (k : ℕ) (D : StageDesign)
    (hH : P.H = sys.H) (hF : P.F = barrier) :
    let d := D.mesh L k
    let price : L.price = d.partner := rfl
    let installed := openingPorts (d := d) sys L price
    HEq (flightPorts P t L k D)
      (elementaryPorts (axes := axes) (m := m) F plan o hs hr (H := sys.H) (barrier := barrier)
        (d := d) (s := t.val) (μ := frameHaar) (D := partnerFrame sys t.val) installed) := by
  dsimp only
  let ports (H : Harmonics) (B : Barrier) :=
    physicalPartnerPorts X₀ H B (D.mesh L k) L.integers (by decide : (0 : ℕ) < 6)
      L.codeBound L.scales (physicalPartnerFrame frameHaar_uniform H) frameHaar_uniform rfl
  have same (H : Harmonics) (B : Barrier) (h : H = sys.H) (h' : B = barrier) :
      HEq (ports H B) (ports sys.H barrier) := by
    subst H B
    rfl
  exact (same P.H P.F hH hF).trans
    (heq_of_eq (ports_at_cut F plan o hs hr (B := sys) (d := D.mesh L k) L rfl))

end Cut

end QG.Scalar.Integration.RegisteredEmission
