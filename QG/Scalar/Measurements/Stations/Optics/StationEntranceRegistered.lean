import QG.Scalar.Measurements.Stations.Optics.StationEntranceFamily
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCompact
import QG.Scalar.Measurements.Area.Multipoles.FlatEquatorPair
import QG.Scalar.Laboratory.Paths.PathHalfSelected

/-! The physical upper form and opening for the same registered cut as the Newton trial. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical.Null Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000

/-- The entrance and writer prices use the Einstein opening and Newton calibration. Both
wait directions, the access inclusions and the compact set of all positive blanks use the
original field, tangent and signed Green theorem. -/
theorem registered_entrance_prices {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 ≤ η → 0 < δ →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {σ : ℝ} {T : Table c}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
      {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.particle = cal.particle →
      F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert),
      let D := newtonKickSlab D₀ S.fit.region.a_pos
      let w := D.field F p o
      let e := D.background F p o
      RegisteredCutOrders (D.final F p o) →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      ∀ (χ : Test) (hχ : Completion χ) {τ κ : ℝ}, 0 < τ → 0 < κ →
      ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,α), B.r = r ∧
            (∃ cost, B.EntrancePrices w cost) ∧
            (∃ d : Diamond e b 0, HEq d (B.D (0,α)) ∧
              ∀ C ≥ B.C, ∃ V : Inverse Barriers.modes d false C,
                ∀ R > 0, FlatWardData V D.S R ∧ FlatAccess w V D.S R) ∧
            ∀ θ ∈ Metric.closedBall (Real.pi*c.G*η^2,α) r,
              StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
                Nonempty (StationEnergyFamily (B.D θ) true) ∧ xNorm 6 (energyData c (B.z θ)) < κ := by
  filter_upwards [QG.Scalar.Dynamics.Einstein.opening_compact_rms c cube] with visible allStages
  filter_upwards [allStages] with j₀ allWords
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hη hδ E cost rate windows motion rotation s
  filter_upwards [allWords D₀ S trial Y hδ windows rotation s] with first allTrials
  intro d d' shell word arcs σ T cal U bnd hU F hP hR hZ axes m p o D w e orders low χ hχ τ κ hτ hκ
  have hOpen := allTrials word arcs bnd hU F hR hZ p o orders low 2 (stationEntrance_seedDirections χ)
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have upper : PathUpperCore (D.final F p o) :=
    pathUpperCore_selected_forward Q (le_max_left 1 _) word.bands.affine (half_pos hB)
      (fun v hv => (word.bands.low v hv).1) S cal bnd Z (by decide) hη F p o hP hR hZ
      (orders.forward (1/2) (by norm_num)) (Barriers.threshold_pos c _) low
  obtain ⟨cost₀,hc,form⟩ := upper.form
  have hRad : e.radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  have h := prescribed_entrance_prices (e := e) hχ (solveEinsteinFlow c) D.flow D.lift_eq
    D.pilot.size hRad D.pilot.time (D.green _ rfl rfl le_rfl le_rfl le_rfl)
    (newton_slab_assigned D F p o) w completedSectors (lateShear c) whiteBasis rfl rfl rfl
    hc form D.positive hOpen hτ hκ
  filter_upwards [h] with α hα
  filter_upwards [hα] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  obtain ⟨B,hB,prices,⟨d,hd,inv⟩,all⟩ := hr
  refine ⟨B,hB,prices,⟨d,hd,?_⟩,all⟩
  intro C hC
  obtain ⟨V⟩ := inv C hC
  exact ⟨V,fun _ hR =>
    ⟨flatWardData_stationaryEquator V D.linearizes hR (solveEinsteinFlow c).base D.lift_eq,
     flatAccess_stationaryEquator w V D.linearizes hR (solveEinsteinFlow c).base D.lift_eq⟩⟩

end QG.Scalar.Measurements.Stations
