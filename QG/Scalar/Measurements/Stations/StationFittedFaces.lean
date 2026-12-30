import QG.Scalar.Measurements.Stations.StationRegisteredFaces
import QG.Scalar.Fields.Flight.Instruments.FlightLines
import QG.Scalar.Fields.Flight.Optics.FlightHeldFrame

/-! A common positive prior, calibrating centre and held-column read for the operating field. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.BH ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations Canonical.MarkRead
open Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open Barriers (modes)
open QG.Scalar.Dynamics.Einstein (ExtractedMarks)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ : ℝ}

/-- Calibration of a countable family of compact label sets. The same centre
gives every mark frame on the closed prior and every signed strong return. -/
def StationFittedMarks (w : Field x) (S : History → Tangent)
    {b : ℝ} {u : Param} (B : SeedBox e hχ b τ u) (hτ : 0 < τ) : Prop :=
  let α := ↥(closedBall u B.r) × ↥(Icc (-τ) τ)
  ∀ K : ℕ → Set Amp, (∀ j, IsCompact (ampLp '' K j)) →
    (∀ j f, f ∈ K j → Amplitude f) →
    ∃ a : ℝ → α → Amp, (∀ l i, Amplitude (a l i)) ∧
      (∀ l i f, Amplitude f → flightSphericalPart f = 0 → pairAmp (a l i) f = 0) ∧
      (∀ l i (R : QG.Scalar.Binding.VacancyRotation) f, Amplitude f →
        pairAmp (a l i) (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp (a l i) f) ∧
      (∀ {C : ℝ} (V : ∀ θ ∈ closedBall u B.r, Inverse modes (B.D θ) true C),
        (∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ))) →
        ∀ (I : Band) (hI : I.B ≤ 7*b/8),
          let P := B.prior hτ V I hI
          ∀ {N : ℕ} {k : Scale N} (U : Slots P k) (θ : P.box),
          Shift (fun i => (P.right θ.val θ.property).f (U.sample θ i false))
            (fun i => (P.right θ.val θ.property).f (U.sample θ i true)) →
          ∀ l > (0:ℝ), ∀ t : ↥(Icc (-τ) τ),
            ∃ M : Frame w k l (fun i s => held S P θ l t.val (U.sample θ i s))
              (atMarkDisk (w := w) (S := S) (θ := θ) (L := l) t.val),
              M.centre = a l (θ,t)) ∧
      ∀ j (V : Set x.H.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
        ∀ i : α, ∀ f ∈ K j, ∀ v ∈ V,
          let z := B.z i.1.val
          let t := i.2.val
          let W := cis (-2*l*(pairAmp (a l i) f).im) •
            (faceFlight w z l t).pull (unitaryOp (w.W (dilate l f)))
          let R := unitaryOp (x.F.D ((S [(z,t)]).inverse f))
          ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε

/-- The cap can be reduced after fixing the mark and occupied word thresholds.
The fitted comparison applies to the selected box before its inverses are chosen. -/
def StationFittedChoices (w : Field x) (U : Optical.Annulus e hχ τ)
    {F : EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) : Prop :=
  ∀ d₀ > (0:ℝ), ∃ d ∈ Ioc (0:ℝ) d₀, StationFaceChoices w U hF hS hτ d ∧
    let cap := min (min (min d (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∀ {b : ℝ} {u : Param} (B : SeedBox e hχ b τ u) {ε : ℝ} {O Q},
      StationOpticalPair B (2*b) ε cap O Q → StationFittedMarks w S B hτ ∧
        ∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B K

/-- Fit the held frames and return estimates using the opening test on the same slab. -/
theorem stationFittedOfOpening {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    (upper : PathUpperCore (D.final F p o))
    (hχ : Completion χ)
    (hOpen : ∀ K : Set Label, IsCompact K →
      K ⊆ Submodule.span ℝ (Set.range (stationEntrance_seedDirections χ)) →
      (∀ z ∈ K, smallData D.s z) → ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ z ∈ K,
        rms (D.final F p o).D.energy (launch (D.field F p o) z L)
          (L * (D.final F p o).Q.cutoff.chart.energy z) (L * ε))
    (hτ : 0 < τ) :
    let w := D.field F p o
    let e := D.background F p o
    let hF : PilotBounds (solveEinsteinFlow c) e D.S :=
      ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩
    ∃ U : Geometry.Optical.Annulus e hχ τ, StationFittedChoices w U hF D.linearizes hτ := by
  intro w e hF
  obtain ⟨U,select⟩ := stationRegisteredFaces D F p o orders low marks upper hχ hOpen hτ
  obtain ⟨d,hd,fit⟩ := flight_registered_spherical D F p o orders low marks hχ hτ
  obtain ⟨dL,hdL,lines⟩ := flight_registered_lines D F p o orders low marks hχ hτ
  refine ⟨U,fun d₀ hd₀ => ⟨min d₀ (min d dL),⟨lt_min hd₀ (lt_min hd hdL),min_le_left ..⟩,
    select _ (lt_min hd₀ (lt_min hd hdL)),?_⟩⟩
  intro cap₀ b₀ u B ε O Q' A
  have hTime : cap₀ ≤ min e.small (e.time/τ) :=
    (min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hSize : cap₀ ≤ min d dL :=
    (min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
  refine ⟨?_,lines B (hSize.trans (min_le_right ..)) A.small⟩
  intro K hK hValid
  obtain ⟨a,ha,hZero,hRot,hReturn⟩ := fit B (hSize.trans (min_le_left ..)) A.small K hK hValid
  refine ⟨a,ha,hZero,hRot,?_,hReturn⟩
  intro c₀ V hV I hI P N k slots θ hShift l hl t
  exact flight_held_frame A.small hτ (min_le_right ..) hTime D.linearizes V hV I hI slots θ
    (abs_le.mpr t.property) hl (lateShear c) completedSectors whiteBasis rfl
    hShift (ha l (θ,t)) (hRot l (θ,t))

/-- Theorem 3 supplies the opening and Theorem 7 the upper form on this same Newton word.
The cut orders and marks are the joint inputs used by the flight theorems. -/
theorem registered_station_faces {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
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
      (∀ U, Canonical.GoodFamily e U →
        ExtractedMarks w e D.S (D.factors F p o) completedSectors U) →
      ∀ (χ : Test) (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ),
      let hF : QG.Scalar.Integration.PilotBounds (solveEinsteinFlow c) e D.S :=
        ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩
      ∃ U : Optical.Annulus e hχ τ, StationFittedChoices w U hF D.linearizes hτ := by
  filter_upwards [QG.Scalar.Dynamics.Einstein.opening_compact_rms c cube] with visible allStages
  filter_upwards [allStages] with j₀ allWords
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hη hδ E cost rate windows motion rotation s
  filter_upwards [allWords D₀ S trial Y hδ windows rotation s] with first allTrials
  intro d d' shell word arcs σ T cal U bnd hU F hP hR hZ axes m p o D w e orders low marks χ hχ τ hτ hF
  have hOpen := allTrials word arcs bnd hU F hR hZ p o orders low 2 (stationEntrance_seedDirections χ)
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have upper : PathUpperCore (D.final F p o) :=
    pathUpperCore_selected_forward Q (le_max_left 1 _) word.bands.affine (half_pos hB)
      (fun v hv => (word.bands.low v hv).1) S cal bnd Z (by decide) hη F p o hP hR hZ
      (orders.forward (1/2) (by norm_num)) (Barriers.threshold_pos c _) low
  exact stationFittedOfOpening D F p o orders low marks upper hχ hOpen hτ

end QG.Scalar.Measurements.Stations
