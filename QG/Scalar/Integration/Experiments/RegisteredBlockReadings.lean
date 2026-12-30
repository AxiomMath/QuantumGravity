import QG.Scalar.Integration.Placement.RegisteredBlockTail
import QG.Scalar.Integration.Experiments.RegisteredDatedFromTail
import QG.Scalar.Integration.Experiments.RegisteredGatesFromSquare
import QG.Scalar.Integration.Experiments.RegisteredSharedSquare
import QG.Scalar.Integration.Experiments.RegisteredTableBounds

/-! The Theorems 5 and 7 measurements at one physical placement before installing the high
clock on the registered cut. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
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
set_option quotPrecheck false in
local notation "energy" => (elementaryBoundary c).boundary.fock.energy

/-- The same small energy square pays the six dated identities
and the Newton comparison. The escape uses just the original
clock puts and the actual displacement on the elementary carrier. -/
theorem eventually_blockReadings (hAdj : A.adjust = 0) (act : FittedFieldAction S.fit)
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
    ∀ (blocks : RegisteredClockBlocks), N ≤ blocks.s.floor → blocks.s = s →
      blocks.OnCarrier V → O.Q = blocks.Q V.map →
      (∀ v, SquareCap (base c) (Real.sqrt (J₀/2)) v → V.map v = v) →
      (PowerOrderOn energy V.map univ (1/2) (1/2) →
        PowerOrderOn energy V.map.symm univ 1 (5/6) →
        NewtonAt D collision S trial Y s d F p (o .final)) ∧
      (ScalarModel.BH.mesh s →
        FieldCutAction (base c) (unitaryOp (H := (base c).H) V.map - 1) →
        ∀ R : Op (base c).H, FieldCutAction (base c) R →
        (∀ j ≥ blocks.s.floor, ∀ v, R (blocks.put j v) = blocks.put j v) →
        (∀ v, finiteCount (base c) 2 v → V.map v = v) →
        Function.Injective copies.s →
        (∀ key, let z := copies.s key
          z.2.2 ≤ 1/16 ∧ (∃ n : ℤ, z.2.1 = n * weight s z.1) ∧ ∃ m : ℕ, z.2.2 = m * s.ζ z.1) →
        (∀ key, uniformFrames (copies.μ key)) →
        (∀ key, (copies.chart key).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole) →
        RadialRegistration.FieldTail Q V (QG.Scalar.Binding.PrivateBinding.bind T) (M.rotation H P)
          O.occupied (M.emission H) ∧ DatedAt collision S F p q ps G) := by
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  obtain ⟨e, he, both⟩ := D.eventually_blockSquare (half_pos hB)
  filter_upwards [both] with N square
  intro σ ℓ hℓ cal U hU s motion first d d' shell W τ K Khead sched T hK prices O M H V
    copies m k ps G Q P F p q o blocks floor hs carrier head fixed
  obtain ⟨low, fixes⟩ := square M H P p (o .final) blocks floor carrier head copies fixed Q
    (fun v hv => (W.bands.low v hv).1)
  constructor
  · have hr := RegisteredOpeningColumns.openingFloor prices.moving (le_refl N)
    obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9 : ℝ) ≤ 12).trans hr) prices.depths
    have late := (M.lateGrowth H P hK prices.depths copies.tuples shift adj).1
    exact newton_of_square D collision S trial cal hU Y hη W F p q (o .final) rfl rfl rfl late low
  · intro mesh place R action puts count one grid frames poles
    have tail := M.fieldTail_of_blocks H P blocks (by rw [hs]; exact mesh) place R action puts
      count head copies one (by rw [hs]; exact grid) frames poles Q W.bands.particle W.free
      (fun out => (W.split out).1)
    exact ⟨tail, dated_of_tail collision S hAdj cal hU act Z Q V M H m k ps G tail e he fixes⟩

end QG.Scalar.Integration.Marked
