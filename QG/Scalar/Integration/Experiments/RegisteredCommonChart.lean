import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Scalar.Integration.Charts.RegisteredSourcedBackground
import QG.Scalar.Fields.Energy.Contact.RelativeEntryDomain

/-! One classical chart on the two registered cuts. Both experiments
retain their own physical placements and operating records. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSlab

open ScalarModel Witness Boson QG.Approximation QG.Scalar.Geometry ChartRestriction

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (q : CutPlan F.stopLaws P k) (o t : OperatingData completedHilbert)

abbrev final := cut (finalCut F p o) D.positive D.chart
abbrev stopped := cut (stoppedCut F q t) D.positive D.chart

abbrev factors : Factors (D.final F p o) :=
  maps (finalCut F p o) D.positive D.chart (registeredFactors F p o)

abbrev field : Field (D.final F p o) :=
  fields (finalCut F p o) D.positive D.chart (Fields.field F.finalLaws p o)

abbrev background : Canonical.Background (D.final F p o) :=
  bg (finalCut F p o) D.positive D.chart D.e

abbrev stoppedBackground : Canonical.Background (D.stopped F q t) :=
  bg (stoppedCut F q t) D.positive D.chart D.e

/-- Both independent choices of availability use precisely D.e on the
same ball. The two thresholds cover the preassigned cap and the actual
scaled evolution, respectively. -/
theorem common :
    let x := D.final F p o
    let y := D.stopped F q t
    let e := D.background F p o
    let b := D.stoppedBackground F q t
    let w := D.field F p o
    x.Q.cutoff.chart = y.Q.cutoff.chart ∧ x.Q.cutoff.chart.radius = D.s ∧
    e.flow = D.e.flow ∧ b.flow = D.e.flow ∧ e.grad = D.e.grad ∧ b.grad = D.e.grad ∧
    e.lift = D.e.lift ∧ b.lift = D.e.lift ∧
    Canonical.Linearizes e D.S ∧ Canonical.Linearizes b D.S ∧
    Canonical.FiniteDependence (x := x) e ∧ Canonical.FiniteDependence (x := y) b ∧
    SignedGreen (solveEinsteinFlow c) (x := x) e D.greenBound ∧
    PilotBounds (solveEinsteinFlow c) e D.S ∧
    Canonical.BH.protectedCentres w e (Barriers.threshold c r₀) ∧
    Canonical.BH.protectedCentres w e (Barriers.threshold c (e.bound * e.small)) := by
  intro x y e b w
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : x.Q.cutoff.chart =
        ChartRestriction.chart (QG.Geometry.einsteinChart c) D.positive D.chart := rfl
    exact hx.trans rfl
  · exact D.linearizes
  · exact D.linearizes
  · exact D.finite
  · exact D.finite
  · exact D.green (x := x) e rfl rfl le_rfl le_rfl le_rfl
  · exact ⟨D.pilot.size, D.pilot.time, D.pilot.singletons, D.pilot.intervals, D.pilot.hessian⟩
  · exact D.centres F p o (D.e.positive.2.2.2.2.le.trans D.radius_le)
  · exact D.centres F p o le_rfl

/-- The field energy estimate is for *all* small data of the smaller
registration. It is supplied just here, after both readings. -/
theorem dynamics (hTraj : Canonical.Trajectories (D.field F p o) (D.background F p o) D.S)
    (hEnergy : RelativeEnergy (D.field F p o))
    (hResponse : Canonical.Response (D.field F p o) (D.background F p o)) :
    Canonical.EinsteinLimit (D.field F p o) (D.background F p o) D.S :=
  ⟨hTraj, hEnergy, hResponse, Fields.exists_xBasis, D.consequences F p o hTraj⟩

/-- The physical domain needed before measuring the opening RMS. -/
theorem launch_domain {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (z : Label) :
    launch (D.field F p o) z L ∈ ((D.final F p o).D.energy.power a).domain := by
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  exact Fields.relativeEntry_assigned_energy_domain assigned (D.field F p o) (lateShear c)
    completedSectors whiteBasis rfl hL z ha

end QG.Scalar.Integration.RegisteredSlab
