import QG.Scalar.Integration.Experiments.RegisteredNewtonPhysical
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinWait
import QG.Scalar.Laboratory.Paths.PathMarked

/-! The paid four-path experiment on the very word used by the
seven Newton waits. The one opening already pays every gate. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock)
open QG.Scalar.Integration.RegisteredEmission (AllDepths PolygonCopies)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {n j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily n}
    (Z : Choice c cube 25 ε j₀ S.design.windows) (Q : FactorMap (elementaryBoundary c))

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "π₀" => (elementaryBoundary c).boundary.fock

/-- The two comparisons are on the common field before the table,
clock and plans. The paid limits do not use the signed comparison. -/
def NewtonMarkedGates (N : ℕ) (opening signed : Prop) : Prop :=
  let j := Barriers.threshold c (D.e.bound * D.e.small)
  ∀ {τ C₀ K : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (copies : PolygonCopies M.generators C₀ N)
    (admitted : ∀ i, Canonical.EmissionCovariance.Data (x := X₀) (M.read.column i))
    (cosine : ∀ i, Canonical.EmissionCovariance.Data (x := X₀)
      ((M.resolution i).bounded (fun t => (Real.cos (M.angle t) : ℂ)) * O.Q i))
    (sine : ∀ i, Canonical.EmissionCovariance.Data (x := X₀)
      ((M.resolution i).bounded (fun t => (Real.sin (M.angle t) : ℂ)) * O.Q i))
    (V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let H := M.bounds hK depths copies.tuples admitted cosine sine
    let P := QG.Scalar.Integration.calibratedPrincipal S cal b (Z.regular Q) V
    let F := M.family H P
    let p := (QG.Scalar.Integration.registeredPlans F m k).1
    let o := operating S F ps G .final
    let X := QG.Scalar.Integration.finalCut F p o
    let f := QG.Scalar.Integration.registeredFactors F p o
    let w := D.field F p o
    ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁), N ≤ d.s.floor →
    (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
    ∀ (E : FieldPrincipalEnclosure d), j/2 ≤ J₁ →
    (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
      (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
    QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map univ (1/2) (1/2) →
    QG.Scalar.Integration.PowerOrderOn (π₀).energy V.map.symm univ 1 (5/6) →
    NewtonLowSquare (D.factors F p o) completedSectors j ∧
    PathUpperCore (D.final F p o) ∧ PathFirstInverse (D.final F p o) ∧
    (opening →
      (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c, Canonical.Gate.GateLimit w R) ∧
      (signed → MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G))

/-- The marked floor precedes the schedule, both distances, the
regular word and every upper frame. In particular the word can use
the very schedule at N. The support and price arguments use the
same two uniform tails as eventually_gateLimits_marked_energy. -/
theorem newton_marked_gates :
    ∀ᶠ N : ℕ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {n j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily n}
    (Z : Choice c cube 25 ε j₀ S.design.windows) (Q : FactorMap (elementaryBoundary c)),
    U.fit = S.fit → 0 ≤ ε →
    ∀ {B K : ℝ}, 0 < B → OuterBands c B K Q.map →
    ∀ {β widths : ℕ → ℝ} {C : ℝ} (P : EinsteinStages S.fit.region β widths C)
    {G : TrialShellBounds S.core.fullSignedRealization.F.energy (P.rows S.design)
      (c.mass * S.blocks.a) (24 * (c.mass / 4800) / c.mass)}
    (Y : QG.Scalar.Integration.RegisteredShellFineTrial (d := S.design)
      (V := physicalReserveData S.core.fullSignedRealization S.blocks
        (trialPhysicalLogCutoff c) S.reserve) S.fit.region G),
    S.fit.flat = Y.joint → ∀ {opening signed : Prop},
    (opening → NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy
      (Z.regular Q).map completedSectors (c.mass * S.blocks.a) (P.rows S.design)) →
    (signed → NewtonTrialFits D.e D.S D.δ (fun z _ t =>
      NewtonBandWait (lateShear c) completedSectors (Z.regular Q).map (c.mass * S.blocks.a)
        (P.rows S.design) z (D.e.flow (energyData c z) t) t .joint)) →
    NewtonMarkedGates D S cal b Z Q N opening signed := by
  filter_upwards [D.eventually_newtonSquare, QG.Scalar.Integration.eventually_registeredMovingFloor]
    with N hSquare hN
  intro A S σ ℓ hℓ cal U b n j₀ ε cube Z Q hU he B K hB bands
    β widths C P G Y hY opening signed dyads wait
  have inverse := QG.Scalar.Integration.RegisteredSplitting.affine (x := base c) (U := Q.map.symm)
    (le_max_left 1 K) bands.inverse.affine zero_le_one
  unfold NewtonMarkedGates
  intro j τ C₀ K₀ sched T O M hK depths copies admitted cosine sine V m k ps grants
    H principal F p o X f w J₁ d floor carrier head E threshold high place reverse
  have low := hSquare M H principal p o d E floor carrier head copies.tuples threshold high
  have hr := QG.Scalar.Integration.RegisteredOpeningColumns.openingFloor hN (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9:ℝ) ≤ 12).trans hr) depths
  have late := (M.lateGrowth H principal hK depths copies.tuples shift adj).1
  obtain ⟨inv, upper, after⟩ := path_selected_energy S cal b Z Q F p
    (QG.Scalar.Integration.registeredPlans F m k).2 o (by decide) he rfl rfl rfl late
    (Barriers.threshold_pos c _) low (le_max_left 1 K) bands.affine
    (half_pos hB) (fun v hv => (bands.low v hv).1) inverse place reverse
  refine ⟨low, upper, inv, fun entry => ?_⟩
  obtain ⟨fit, trial⟩ := newton_selected_dyads S P Y hY hU b (Z.regular Q)
    (dyads entry) D F rfl rfl p o
  obtain ⟨gates, finish⟩ := gateLimits_registered_placed D F p o low upper inv _ after trial
  refine ⟨gates, fun flights => ?_⟩
  have exit := newton_einstein_wait S P Y b fit D (Z.regular Q)
    (weight := .joint) (wait flights) F rfl rfl p o
  have result := finish exit
  exact ⟨result.1, result.2.1, result⟩

end QG.Scalar.Laboratory
