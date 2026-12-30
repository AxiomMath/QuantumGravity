import QG.Scalar.Integration.Experiments.RegisteredDatedFromTail
import QG.Scalar.Integration.Experiments.RegisteredGatesFromSquare
import QG.Scalar.Integration.Experiments.RegisteredProfileWord
import QG.Scalar.Integration.Experiments.RegisteredSharedSquare
import QG.Scalar.Integration.Experiments.RegisteredTailActions
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedTurns

/-! Both marked readings after a placement extension. The threshold
is fixed at the sourced slab and the strict square is paid just once.
The two displacement actions may be proved by composition. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredClockBlocks (ofClock)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEmission (PolygonCopies)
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
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)
local notation "stage" => (fun j => S.design.windows.stage (r j))
set_option quotPrecheck false in
local notation "energy" => (elementaryBoundary c).boundary.fock.energy

/-- The interval works simultaneously on all six dated factors
and the actual strict Newton square. The opening and the signed
wait use the two graph orders on the resulting placement. -/
theorem eventually_applied (hAdj : A.adjust = 0) (act : FittedFieldAction S.fit)
    (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ))
      {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (hU : U.fit = S.fit)
      {s : Schedule} {motion : Bool → NewtonLocalGroup c} {first : ℕ} {d d' : ℕ → ℝ}
      {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first d d' shell)
      {τ K Khead : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N}, 17 ≤ K → TableBounds T K Khead →
    ∀ {O : RegisteredReserveInputs (.marked T)} (M : Opening O) (H : M.Bounds)
      (V : FactorMap (elementaryBoundary c)) (copies : PolygonCopies M.generators (max 22 sched.C) N)
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := M.family H P
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    let X := finalCut F p (o .final)
    let f := registeredFactors F p (o .final)
    ∀ (u : Canonical.BH.HighClock X f J₀), N ≤ u.s.floor → u.s = s →
      (ofClock F p (o .final) u).OnCarrier V → O.Q = (ofClock F p (o .final) u).Q V.map →
      (∀ v, SquareCap (base c) (Real.sqrt (J₀/2)) v → V.map v = v) →
      (PowerOrderOn energy V.map univ (1/2) (1/2) →
        PowerOrderOn energy V.map.symm univ 1 (5/6) →
        NewtonAt D collision S trial Y s d F p (o .final)) ∧
      (FieldCutAction X (unitaryOp f.placement - 1) →
        FieldCutAction X (fieldClockRange u).starProjection →
        (∀ v, finiteCount X 2 v → f.placement v = v) →
        Function.Injective copies.s →
        (∀ key, let z := copies.s key
          z.2.2 ≤ 1/16 ∧ (∃ n : ℤ, z.2.1 = n * weight s z.1) ∧ ∃ m : ℕ, z.2.2 = m * s.ζ z.1) →
        (∀ key, uniformFrames (copies.μ key)) →
        (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) →
        DatedAt collision S F p q ps G) := by
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  obtain ⟨e, he, both⟩ := D.eventually_sharedSquare (half_pos hB)
  filter_upwards [both] with N square
  intro σ ℓ hℓ cal U hU s motion first d d' shell W τ K Khead sched T hK prices O M H V
    copies m k ps G Q P F p q o X f u floor hs carrier head fixed
  obtain ⟨low, fixes⟩ := square M H P p (o .final) u floor carrier head copies fixed Q
    (fun v hv => (W.bands.low v hv).1)
  constructor
  · have hr := RegisteredOpeningColumns.openingFloor prices.moving (le_refl N)
    obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9 : ℝ) ≤ 12).trans hr) prices.depths
    have late := (M.lateGrowth H P hK prices.depths copies.tuples shift adj).1
    exact newton_of_square D collision S trial cal hU Y hη W F p q (o .final) rfl rfl rfl late low
  · intro place clock count one grid frames poles
    have tail := M.fieldTail_of_actions H P p (o .final) u place clock count head copies
      one (by rw [hs]; exact grid) frames poles Q W.bands.particle W.free (fun out => (W.split out).1)
    exact dated_of_tail collision S hAdj cal hU act Z Q V M H m k ps G tail e he fixes

variable {D collision S trial Y}

/-- The opening consumes only the two momentum profiles. The same
incident band and seven signed turns then give both measurements. -/
theorem NewtonAt.profiles {s : Schedule} {d : ℕ → ℝ}
    {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
    (h : NewtonAt D collision S trial Y s d F p o)
    (ha : S.blocks.a ≤ 1) (slow : ∀ᶠ j in atTop, b j ≤ j)
    {rate : ℕ → ℝ}
    (opening : NewtonMomentumProfiles c (Y.A true) S.design.windows rate →
      NewtonMomentumColour c s visible stage Y.K (Y.A true) (nearTest c S.design.g d))
    (input : NewtonMomentumProfiles c (Y.A true) S.design.windows rate) :
    let w := D.field F p o
    (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
      (NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
        NewtonSignedTurns S trial s visible stage Y.K (Y.A true) (nearTest c S.design.g d)
          z (D.e.flow (energyData c z) t) t (newtonTrialCentres D.e z t)) →
        MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) := by
  obtain ⟨limits, finish⟩ := h.2.2.2 (opening input)
  exact ⟨limits, fun paths => finish (newton_signed_trials S trial ha slow D.e D.S D.δ paths)⟩

end QG.Scalar.Integration.Marked
