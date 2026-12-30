import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOriginal

/-! Both physical Ward comparisons on any of the registered slabs.
One cut plan supplies the estimates for every positive delay. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.Shares Canonical.Null
open Witness Boson QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem flight_frame_ward_on_slab {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) {τ : ℝ} (hτ : 0 < τ) :
    StationWardEstimates (D.background F p o) τ := by
  have hRadius : (D.background F p o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  have signed : SignedGreen (solveEinsteinFlow c) (D.background F p o) D.greenBound :=
    D.green _ rfl rfl le_rfl le_rfl le_rfl
  have price := flight_frame_ward_averages (solveEinsteinFlow c) D.flow D.lift_eq
    D.pilot.size hRadius D.pilot.time signed hτ
  have spectrum := price.packets.spectral (solveEinsteinFlow c).base D.lift_eq hRadius hτ
  exact spectrum.ward (solveEinsteinFlow c) D.flow D.lift_eq D.pilot.size
    hRadius D.pilot.time signed hτ

open Filter Set Metric
open scoped Topology

/-- A common constant for the two half-norm and restored-energy
comparisons, before either positive inverse or angular list is chosen. -/
theorem flight_frame_ward_comparisons {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) {τ : ℝ} (hτ : 0 < τ) {χ : Test} (hχ : Completion χ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let u : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox (D.background F p o) hχ b τ u, B.r = r →
      ∀ {δ ε : ℝ} {O Q} (A : StationOpticalPair B (2*b) ε δ O Q),
        ∃ C ≥ max B.C A.large.C,
          (∀ θ hθ, (A.small.family θ hθ).comparison C) ∧
          (∀ θ hθ, (A.outer.family θ hθ).comparison C) := by
  have hRadius : (D.background F p o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  have signed : SignedGreen (solveEinsteinFlow c) (D.background F p o) D.greenBound :=
    D.green _ rfl rfl le_rfl le_rfl le_rfl
  have ward := flight_frame_ward_on_slab D F p o hτ
  filter_upwards [ward.energy hχ (solveEinsteinFlow c) D.flow D.lift_eq D.pilot.size
    hRadius D.pilot.time signed hτ] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro u B hB δ ε O Q A
  obtain ⟨T,U,hT,hU,price⟩ := flight_cone_transport A
  -- The reference band enters the flat energy transfer only.
  let I : Band := ⟨b/2,b/4,by constructor <;> linarith only [B.spans.1]⟩
  obtain ⟨M,hM,inner⟩ := hr b ⟨le_rfl,A.lengths.1.le⟩ B hB T hT I
  obtain ⟨N,hN,outer⟩ :=
    hr (2*b) ⟨A.lengths.1.le,le_rfl⟩ A.large (A.same.trans hB) U hU I
  exact price I M N hM hN inner outer

end QG.Scalar.Fields
