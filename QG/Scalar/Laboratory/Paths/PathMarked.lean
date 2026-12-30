import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Integration.Experiments.RegisteredMarkedNewton
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection
import QG.Scalar.Integration.Placement.RegisteredPricedOpening
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialRestriction
import QG.Scalar.Laboratory.Paths.PathHalfSelected
import QG.Scalar.Laboratory.Paths.PathMomentumTrial
import QG.Scalar.Laboratory.Paths.PathSelectedEnergy
import QG.Scalar.Laboratory.Paths.PathTrial

/-! Newton calibration and the paid gate on one marked opening. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock ActiveBins)
open QG.Scalar.Integration.RegisteredEmission (AllDepths PolygonCopies)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows) (he : 0 ≤ ε)

include he

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "π₀" => (elementaryBoundary c).boundary.fock

/-- Select the floor before the table, high copies or operating law.
The smaller chart retains the chosen six radial maps. Its orders
and the five-map square identity are available before the two field
tests, with one common true price for the paths and calibration. -/
theorem eventually_entanglement_marked :
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ K : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (Q V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal b (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      let X := QG.Scalar.Integration.finalCut F p o
      let f := QG.Scalar.Integration.registeredFactors F p o
      let w := D.field F p o
      let e := D.background F p o
      let radial := newtonRestrictedRadial D.positive D.chart
        (rareReturnRegisteredRadial S b F rfl p o)
      17 ≤ K → AllDepths C₀ K N → PolygonCopies M.generators C₀ N →
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁) {B₀ : Canonical.ClockEntry.Bins},
      ActiveBins d B₀ → N ≤ d.s.floor →
      (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      QG.Scalar.Integration.RegisteredHead.OnStrips X₀ N V.map →
      (∀ i v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,i) 0).reads v → V.map v = v) →
      ∀ (E : FieldPrincipalEnclosure d), j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      QG.Scalar.Integration.JointOrders π₀ Q.map → QG.Scalar.Integration.JointOrders π₀ V.map →
      ∀ {A₀ A₁ δ : ℝ}, 1 ≤ A₀ → 1 ≤ A₁ →
      (∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
        boundedEnergy (base c) (A₀ * (1+t)) (Q.map v)) →
      (∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
        boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v)) →
      0 < δ → (∀ v, boundedEnergy (base c) δ v → Q.map v = v) →
      (∀ t, 0 < t → QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map univ t t) →
      (∀ t η, 0 < t → 0 < η → QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map.symm univ (t+η) t) →
      QG.Scalar.Integration.RegisteredCutOrders (D.final F p o) ∧
        NewtonLowSquare (D.factors F p o) completedSectors j ∧ PathUpperCore (D.final F p o) ∧
        (NewtonTrialOpening radial e (lateShear c) completedSectors →
          NewtonKicks w e ∧
          (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R) ∧
          (NewtonTrialFits e D.S D.δ (NewtonLowEnergyFit w e completedSectors) →
            Canonical.Entanglement w c.G)) := by
  intro j
  filter_upwards [D.eventually_newtonSquare, QG.Scalar.Integration.eventually_registeredMovingFloor]
    with N hSquare hN
  intro τ C₀ K sched T O M H Q V m k ps G P F p o X f w e R₀ hK depths copies
    J₁ d B₀ bins floor carrier head strips radial E threshold high hQ hV A₀ A₁ δ
    h₀ h₁ forward inverse hd fixed place reverse
  have low := hSquare M H P p o d E floor carrier head copies.tuples threshold high
  have orders := (M.selectedOrders S cal b Z Q V H m k ps G D hK depths hN copies
    d floor bins carrier head strips radial hQ hV h₀ h₁ forward inverse place reverse).2.1
  have upper := pathUpperCore_selected Q h₀ forward hd fixed S cal b Z (by decide) he F p o
    rfl rfl rfl ⟨orders.forward, orders.inverse, orders.joint⟩ (Barriers.threshold_pos c _) low
  refine ⟨orders, low, upper, fun trial => ?_⟩
  obtain ⟨kicks, gates⟩ := gateLimits_registered_trial D F p o orders low (R := R₀) trial upper
  exact ⟨kicks, gates, fun fit =>
    entanglement_of_gateLimits (newton_registered_low D F p o kicks fit) gates⟩

/-- The Theorem 7 application requires only the forward half power and a
first-to-five-sixths inverse at the principal placement. The actual marked shifts supply
the late inverse. The carrier and head identities are used only to protect the Newton
square. -/
theorem eventually_gateLimits_marked_energy :
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ K : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (Q V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal b (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      let X := QG.Scalar.Integration.finalCut F p o
      let f := QG.Scalar.Integration.registeredFactors F p o
      let w := D.field F p o
      let e := D.background F p o
      let R := newtonRestrictedRadial D.positive D.chart
        (rareReturnRegisteredRadial S b F rfl p o)
      17 ≤ K → AllDepths C₀ K N → PolygonCopies M.generators C₀ N →
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁), N ≤ d.s.floor →
      (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      ∀ (E : FieldPrincipalEnclosure d), j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      ∀ {A₀ δ : ℝ}, 1 ≤ A₀ →
      (∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
        boundedEnergy (base c) (A₀ * (1+t)) (Q.map v)) →
      0 < δ → (∀ v, boundedEnergy (base c) δ v → Q.map v = v) →
      QG.Scalar.Integration.PowerOrderOn (π₀).energy Q.map.symm univ 1 1 →
      QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map univ (1/2) (1/2) →
      QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map.symm univ 1 (5/6) →
      NewtonLowSquare (D.factors F p o) completedSectors j ∧
        PathUpperCore (D.final F p o) ∧ PathFirstInverse (D.final F p o) ∧
        (NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis →
          (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
          (NewtonTrialFits e D.S D.δ (fun z _ =>
            NewtonTrialExit R e (lateShear c) completedSectors whiteBasis z) →
              Canonical.Entanglement w c.G)) := by
  intro j
  filter_upwards [D.eventually_newtonSquare, QG.Scalar.Integration.eventually_registeredMovingFloor]
    with N hSquare hN
  intro τ C₀ K sched T O M H Q V m k ps G P F p o X f w e R hK depths copies
    J₁ d floor carrier head E threshold high A₀ δ h₀ forward hd fixed inverse place reverse
  have low := hSquare M H P p o d E floor carrier head copies.tuples threshold high
  have hr := QG.Scalar.Integration.RegisteredOpeningColumns.openingFloor hN (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9:ℝ) ≤ 12).trans hr) depths
  have late := (M.lateGrowth H P hK depths copies.tuples shift adj).1
  obtain ⟨inv, upper, after⟩ := path_selected_energy S cal b Z Q F p
    (QG.Scalar.Integration.registeredPlans F m k).2 o (by decide) he rfl rfl rfl late
    (Barriers.threshold_pos c _) low h₀ forward hd fixed inverse place reverse
  exact ⟨low, upper, inv, gateLimits_registered_placed D F p o low upper inv R after⟩

end QG.Scalar.Laboratory
