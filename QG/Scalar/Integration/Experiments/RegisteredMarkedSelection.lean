import QG.Scalar.Integration.Experiments.RegisteredMarkedOrders
import QG.Scalar.Integration.Emission.RegisteredPolygonShift
import QG.Scalar.Integration.Placement.RegisteredInstalledOrders
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement

/-! The two registered operating laws for the slow table, using the chosen calibration and
the same regular and placement maps at every physical price. -/

noncomputable section
open Set

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open RegisteredClockBlocks (ofClock ActiveBins)
open RegisteredHead (OnStrips)
open RegisteredEmission (PolygonCopies AllDepths)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "P" => calibratedPrincipal S cal b (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => operating S F ps G
local notation "X" => finalCut F p (o CalibrationFit.final)
local notation "f" => registeredFactors F p (o CalibrationFit.final)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "π₀" => completedSectors.fock c.hbar

open private waveConclusion_of_selection from QG.Scalar.Integration.Calibration.RegisteredSelectedWaves
open private orderedAt countAtBase from QG.Scalar.Integration.Placement.RegisteredOrderedSelection

/-- The particle factor and signed radial product agree on the nose
with the two factors of the calibrated principal selection. -/
theorem selectedWaves : waveConclusion S F p q ps G :=
  waveConclusion_of_selection S cal b F p q ps G (L.cover H P) rfl rfl

/-- The low occupations follow from the actual enclosing projection
of the high clock and the retained outer count-four sector. -/
theorem selectedEnds {J : ℝ} {d : Canonical.BH.HighClock X f J}
    (enclosure : FieldPrincipalEnclosure d)
    (hQ : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v) :
    RegisteredOpeningColumns.OrderedAt F p (o .final)
      (RadialRegistration.atCut F p (o .final) S.core.fullSignedPackets) :=
  orderedAt Z Q F p (o .final)
    (RegisteredOpeningColumns.calibratedAt S cal b F p q ps G rfl rfl)
    (L.cover H P) enclosure.low rfl
    (fun v hv => RegisteredSplitting.outer_fixes_one Q hQ v ((countAtBase F p (o .final)).1 hv))

/-- The original clock and polygon copies pay both shift cuts and
the full carrier price before restricting either registration. -/
theorem selectedOrders {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {C₀ K : ℝ} (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (hn : 5 * ((floor N : ℝ) + 1/2)^4 ≤ r N)
    (copies : PolygonCopies L.generators C₀ N)
    {J : ℝ} (d : Canonical.BH.HighClock X f J) (hf : N ≤ d.s.floor)
    {bins : Canonical.ClockEntry.Bins} (active : ActiveBins d bins)
    (carrier : (ofClock F p (o .final) d).OnCarrier V)
    (head : O.Q = (ofClock F p (o .final) d).Q V.map)
    (strips : OnStrips (base c) N V.map)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v → V.map v = v)
    (hQ : JointOrders π₀ Q.map) (hV : JointOrders π₀ V.map)
    {A₀ A₁ : ℝ} (ha : 1 ≤ A₀) (hb : 1 ≤ A₁)
    (forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (place : ∀ t, 0 < t → PowerOrderOn E V.map univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V.map.symm univ (t+η) t) :
    RegisteredProductOrders F ∧ RegisteredCutOrders (D.final F p (o .final)) ∧
      RegisteredCutOrders (D.stopped F q (o .stopped)) := by
  have hw := RegisteredOpeningColumns.calibratedAt S cal b F p q ps G rfl rfl
  have hr := RegisteredOpeningColumns.openingFloor hn (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9:ℝ) ≤ 12).trans hr) depths
  have laws := L.productOrders H P p q (o .final) (o .stopped)
    hK depths copies.tuples shift adj d active (RegisteredOpeningColumns.openingFloor hn hf)
    carrier head strips radial hw (Z.numberGraphs Q hQ) hV
    (Z.regularPowers Q ha hb forward inverse) (RegisteredSplitting.placementPowers V place reverse)
  exact ⟨laws.1, D.cutOrders laws.2.1 laws.2.2⟩

end QG.Scalar.Integration.Marked.Opening
