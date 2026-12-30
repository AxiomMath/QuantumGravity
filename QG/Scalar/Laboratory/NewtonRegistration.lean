import QG.Scalar.Integration.Calibration.RegisteredSelectedWaves
import QG.Scalar.Laboratory.NewtonPlacementOrders
import QG.Scalar.Laboratory.Newton.Flow.NewtonSelectWord

/-! Both calibrated registrations and the local experiment on their
common Einstein chart. The operating tables can be chosen last. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredNearby RegisteredContinuation
open Scattering.AnnularFrame
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit solveEinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


open private waveConclusion_of_selection from QG.Scalar.Integration.Calibration.RegisteredSelectedWaves

/-- Evidence on the very cut on which the experiment is performed.
The same field has the affine RMS and the signed readings. -/
structure NewtonRegistration {c : Constants} {x : Realized c} (w : Field x) (f : Factors x)
    (e : Canonical.Background x) (T : History → Tangent) (S : Sectors x.H) : Prop
    extends NewtonPathReadings w e S where
  scalar : ScalarContinuum x
  arrays : installedArrays x
  assigned : Assigned x f
  bounds : Canonical.FactorBounds f
  supports : Canonical.NewSupports f
  stopped : Canonical.StoppedFit x f
  boundary : x.θ.boundary = (lateShear c).boundary S whiteBasis
  orders : RegisteredCutOrders x
  solved : e.flow = (solveEinsteinFlow c).flow
  grad : e.grad = (solveEinsteinFlow c).gradient.grad
  linearizes : Canonical.Linearizes e T
  finite : Canonical.FiniteDependence (x := x) e
  centres : Canonical.BH.protectedCentres w e (Barriers.threshold c (e.bound * e.small))
  square : NewtonLowSquare f S (Barriers.threshold c (e.bound * e.small))
  kicks : NewtonKicks w e

/-- A single test on the ordered placement supplies both energy
directions at every pair of plans and candidate availability.
The common thresholds are those of the chosen evolution. -/
theorem newton_register_word {c : Constants} {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon)
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    (h : NewtonReadingsOnWord D trial word)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit) (F : FactorFamily (elementaryBoundary c))
    (hp : F.particle = cal.particle)
    (hr : F.radial = RadialRegistration.factor S.core (S.bounds U hU))
    (hz : F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R))
    (sectors : LowSectorIdentities F)
    (placement : NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map)
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (ps : CalibrationFit → List Probe) (G : Grants) :
    let o := operating S F ps G
    waveConclusion S F p q ps G ∧
    (D.final F p (o .final)).Q.cutoff.chart = (D.stopped F q (o .stopped)).Q.cutoff.chart ∧
    NewtonRegistration (D.field F p (o .final)) (D.factors F p (o .final))
      (D.background F p (o .final)) D.S completedSectors := by
  intro o
  obtain ⟨orders, low⟩ :=
    newton_placement_orders D S word (S.bounds U hU) F hr hz placement p (o .final)
  obtain ⟨_, kicks, readings⟩ := h cal hU F hp hr hz p (o .final) orders low
  obtain ⟨_, _, scalar, arrays, assigned, bounds, supports, _, _, stopped, _⟩ :=
    ChartRestriction.pair D.positive D.chart F p q (o .final) (o .stopped)
  exact ⟨waveConclusion_of_selection S cal (S.bounds U hU) F p q ps G sectors hp hr,
    (D.common F p q (o .final) (o .stopped)).1,
    ⟨readings, scalar, arrays, assigned, bounds, supports sectors, stopped, rfl, orders,
      D.flow, D.grad, D.linearizes, D.finite, D.centres F p (o .final) le_rfl, low, kicks⟩⟩

end QG.Scalar.Laboratory
