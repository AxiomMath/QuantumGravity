import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Integration.Experiments.RegisteredDatedOnMarked
import QG.Scalar.Integration.Experiments.RegisteredNewtonOnMarked
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays

/-! The measured ends and the Newton trials of a single physical
word. Choose the tail before any of the five unitary factors or the
distances of their masks, and before the placement and table. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredClockBlocks (ofClock)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEmission (AllDepths PolygonCopies)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)
local notation "stage" => (fun j => S.design.windows.stage (r j))
set_option quotPrecheck false in
local notation "energy" => (elementaryBoundary c).boundary.fock.energy

/-- The two remaining global tests use precisely the same installed
kernel and near mask. The opening alone suffices for the gate limits. -/
def NewtonAt (s : Schedule) (distance : ℕ → ℝ) (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) : Prop :=
  let near := nearTest c S.design.g distance
  let w := D.field F p o
  NewtonLowSquare (D.factors F p o) completedSectors J₀ ∧
    PathUpperCore (D.final F p o) ∧ PathFirstInverse (D.final F p o) ∧
    (NewtonMomentumColour c s visible stage Y.K (Y.A true) near →
      (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
      (NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
        NewtonTurnFlight s visible stage Y.K (Y.A true) near (lateShear c)
          (c.mass * S.blocks.a) (trial.stages.rows S.design) z (D.e.flow (energyData c z) t) t) →
        MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G))

/-- Both readings at the same registration. The polygon grid and
the two placement estimates can be used independently. -/
def Readings (N : ℕ) : Prop :=
  ∀ {s : Schedule}, s.floor = N →
    ∀ {motion : Bool → NewtonLocalGroup c} {first : ℕ} {distance other : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first distance other shell),
    let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
    RegisteredHead.OnStrips (base c) N (Z.regular Q).map ∧
    JointOrders (base c).F (Z.regular Q).map ∧
    ∀ {τ C₀ K : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : RegisteredReserveInputs (.marked T)}
      (M : Opening O) (H : M.Bounds) (V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
      let F := M.family H P
      let p := (registeredPlans F m k).1
      let q := (registeredPlans F m k).2
      let o := operating S F ps G
      let X := finalCut F p (o .final)
      let f := registeredFactors F p (o .final)
      let R := newtonRestrictedRadial D.positive D.chart
        (rareReturnRegisteredRadial S (S.bounds U hU) F rfl p (o .final))
      17 ≤ K → AllDepths C₀ K N → ∀ copies : PolygonCopies M.generators C₀ N,
      R.upper.fit.flat = trial.trial.joint ∧
      ∀ (d : Canonical.BH.HighClock X f J₀), d.s = s →
      (ofClock F p (o .final) d).OnCarrier V → O.Q = (ofClock F p (o .final) d).Q V.map →
      ∀ E : FieldPrincipalEnclosure d, (∀ u ∈ E.generators,
        Canonical.BodyPlacement.Supported (base c) u (fun _ k _ => J₀/2 ≤ ∑ i, frequency c (k i)^2)) →
      (Function.Injective copies.s →
        (∀ key, let u := copies.s key
          u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight s u.1) ∧ ∃ m : ℕ, u.2.2 = m * s.ζ u.1) →
        (∀ key, uniformFrames (copies.μ key)) →
        (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) →
        DatedAt collision S F p q ps G) ∧
      (PowerOrderOn energy V.map univ (1/2) (1/2) →
        PowerOrderOn energy V.map.symm univ 1 (5/6) →
        NewtonAt D collision S trial Y s distance F p (o .final))

/-- Pay both openings before the common marked floor. Every later
choice of positions and every marked table at that floor work. -/
theorem eventually_readings (hAdj : A.adjust = 0) (act : FittedFieldAction S.fit) (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, Readings D collision S trial cal hU Y N := by
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have hJ : 0 < J₀ := Barriers.threshold_pos c _
  filter_upwards [Z.outer_strips, eventually_dated_on_marked collision S hAdj hB hJ,
    eventually_newton_on_marked D S cal (S.bounds U hU) hU Z hη trial.stages trial.bounds
      trial.trial trial.resolution trial.controls trial.positive trial.unbounded trial.cost]
    with N strips dated newton
  intro s hs motion first distance other shell W Q
  refine ⟨strips Q W.bands, Z.numberGraphs Q W.joint, ?_⟩
  intro τ C₀ K sched T O M H V m k ps G P F p q o X f R hK depths copies
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU, trial.resolution]
  refine ⟨hFlat, ?_⟩
  intro d hd carrier head E high
  have floor : N ≤ d.s.floor := by rw [hd, hs]
  constructor
  · intro one grid frames poles
    refine dated cal hU act Z Q V W.bands W.free W.split M H m k ps G d E floor carrier head
      high copies one ?_ frames poles
    rw [hd]
    exact grid
  · intro forward reverse
    obtain ⟨_, low, upper, inv, use⟩ := newton W.U₀ W.Ug W.Sa W.Ss W.R hB W.bands W.soft
      M H V m k ps G hK depths copies d floor carrier head E (half_le_self hJ.le) high forward reverse
    obtain ⟨opening, wait⟩ := W.calibration trial.stages trial.controls trial.positive
      trial.unbounded trial.width trial.cost trial.margin
    refine ⟨low, upper, inv, ?_⟩
    intro colour
    obtain ⟨gates, finish⟩ := use (opening colour)
    exact ⟨gates, fun paths => finish (wait D paths)⟩

end QG.Scalar.Integration.Marked
