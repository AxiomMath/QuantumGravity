import QG.Scalar.Fields.Flight.Corrections.FlightFrameWeakCorrections
import QG.Scalar.Measurements.Stations.Ward.StationWardFaces
import QG.Scalar.Measurements.Survey.Grazing.StationSymbolTransport
import QG.Scalar.Measurements.Stations.StationMeasuredFaces

/-! The measured station family with the physical signed corrections installed. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : EinsteinFlow c} {τ : ℝ}

/-- The time-frequency estimate on the two installed readings.
The period and cutoff may depend on the compact set of station times. -/
def StationTimeEstimates (e : Canonical.Background x) (τ : ℝ) : Prop :=
  ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
  ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ (B : SeedBox e hχ b τ p), B.r = r →
    ∀ {cap ε : ℝ} {O Q} (A : StationOpticalPair B (2*b) ε cap O Q), cap ≤ δ →
    ∀ {y : ℝ} {I : Band}, StationCellPatch b y B.r I →
    ∀ {C : ℝ} (W : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
      (W₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
    (∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ))) →
    (∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ))) →
    ∀ J : Set ℝ, IsCompact J → J ⊆ Ioo 0 b →
      ∃ l ∈ Ioo 0 b, ∃ ψ, StationTimeCutoff J l ψ ∧ StationTemporalEstimate B Q l ψ

/-- One auxiliary cone supplies the prices at both radii. The signed
corrections are valid throughout the pilot thickening with a single
threshold chosen before the centre, the probes and the annulus. -/
theorem stationNetworks_of_ward
    (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (fitted : ∀ (χ : Test) (hχ : Completion χ), ∃ U : Optical.Annulus e hχ τ,
      StationFittedChoices w U hF hS hτ)
    (ward : StationWardEstimates e τ) (time : StationTimeEstimates e τ) :
    StationNetworkFamily w e S hτ := by
  obtain ⟨κ,hκ,weak⟩ := flight_frame_weak_corrections F hτ
  obtain ⟨cap,hcap,V,hV,install⟩ := pilotGrazingWeakCorrections F hτ hκ
  apply stationNetworks_of_symbols (smallRow := true) w hF hS hτ hLift hRadius hFlow
    sh sectors basis hx fitted
  intro χ hχ
  obtain ⟨δ,hδ,windows⟩ := time χ hχ
  refine ⟨min δ cap,lt_min hδ hcap,?_⟩
  filter_upwards [windows,ward.energy hχ F hFlow hLift hF.size hRadius hF.time hGreen hτ]
    with a ha ea
  filter_upwards [ha,ea] with b hb eb
  filter_upwards [hb,eb] with η hη eη
  filter_upwards [hη,eη] with r hr er
  intro p B hB d ε O Q A hCap y I patch R R₁ hR hR₁
  obtain ⟨K,hK,inner⟩ := er b ⟨le_rfl,A.lengths.1.le⟩ B hB R hR I
  obtain ⟨N,hN,outer⟩ :=
    er (2*b) ⟨A.lengths.1.le,le_rfl⟩ A.large (A.same.trans hB) R₁ hR₁ I
  refine ⟨K,hK,N,hN,inner,outer,?_⟩
  intro C W W₁ hW hW₁
  refine ⟨hr B hB A (hCap.trans (min_le_left ..)) patch W W₁ hW hW₁,?_⟩
  intro ρ _ inside small J
  exact install B hFlow hLift inside (fun β hβ => (small β hβ).trans_le (min_le_right ..))
    J (weak V hV B hFlow hLift J)

open QG.Scalar.Integration Witness QG.Approximation

set_option backward.isDefEq.respectTransparency false in
/-- Retain the surveyed family before projecting both statements at the
same measured Einstein registration. -/
theorem stationMeasuredTime (c : Constants) :
    ∃ reg : QG.Scalar.Measurements.Laboratory.Registration c,
      let w := reg.field
      let e := reg.D.background reg.F reg.p reg.o
      let S := reg.D.S
      MeasuredG w c.G ∧ Canonical.EinsteinLimit w e S ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationWardEstimates e τ → StationTimeEstimates e τ →
        Canonical.Boundary w e S ∧ Canonical.Pilot w e S ∧ StationNetworkFamily w e S hτ := by
  obtain ⟨reg,_,_,_,einstein,_,measured,_,fit⟩ := stationMeasuredFaces c
  refine ⟨reg,measured.measured,einstein,?_⟩
  intro τ hτ ward time
  have hRadius : (reg.D.background reg.F reg.p reg.o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← reg.D.base]
    exact reg.D.radius.le.trans (reg.D.A.subset.trans reg.D.A.gradient.subset)
  have hF : PilotBounds (solveEinsteinFlow c) (reg.D.background reg.F reg.p reg.o) reg.D.S :=
    ⟨reg.D.pilot.size,reg.D.pilot.time,reg.D.pilot.singletons,reg.D.pilot.intervals,reg.D.pilot.hessian⟩
  have hGreen : SignedGreen (solveEinsteinFlow c) (reg.D.background reg.F reg.p reg.o)
      reg.D.greenBound := reg.D.green _ rfl rfl le_rfl le_rfl le_rfl
  have networks := stationNetworks_of_ward reg.field hF reg.D.linearizes hτ reg.D.lift_eq
    hRadius reg.D.flow hGreen (lateShear c) completedSectors whiteBasis rfl
    (fun χ hχ => fit χ hχ hτ) ward time
  exact ⟨networks.pilot.boundary,networks.pilot,networks⟩

end QG.Scalar.Measurements.Stations
