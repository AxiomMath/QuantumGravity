import QG.Scalar.Dynamics.Radiation.Counting.SharpRegisteredReturns
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! Sharpness of the outgoing and true charge graphs at the marked opening. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The actual carrier of the restricted clock gives the hard-leg fraction
on every source vector of the inverse-placed two-sided cut. -/
theorem sharpLateClockSourceSupport_of_carrier
    {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert) {J : ℝ}
    (d : Canonical.BH.HighClock (D.final F p o) (D.factors F p o) J)
    (carrier : (registeredLateSourceBlocks D F p o d).OnCarrier F.placement) :
    LateClockSourceSupport d (1/20) := by
  intro j hj u n
  filter_upwards [carrier j hj u n] with k hk σ hn
  exact (hk σ hn).bounds.2.2.2

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

/-- The orders used for necessity use the full arbitrarily small placement
loss on the marked opening. The strict margin is available at every order. -/
theorem sharpReturns_of_selectedOpening :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G CalibrationFit.final
    let f := D.factors F plans.1 op
    let w := D.field F plans.1 op
    ∀ {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {b : Radius} {calBody : Body.Calibration b} {M : Body.Assignment f calBody}
    (_bind : Binding M) {table : Canonical.BH.IdleLaw.Table Y}
    {place : Canonical.BH.IdleLaw.Placement M table} {chart : Canonical.BH.IdleLaw.Chart place}
    (_link : Canonical.BH.IdleLaw.Link place chart)
    (_carrier : (registeredLateSourceBlocks D F plans.1 op Y.clock).OnCarrier V)
    {A₀ A₁ : ℝ} (_ha : 1 ≤ A₀) (_hb : 1 ≤ A₁)
    (_forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (_inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    Canonical.SharpReturns w (D.background F plans.1 op) := by
  intro P F plans op f w J barrier Y b calBody M bind table place chart link carrier A₀ A₁
    ha hb forward inverse reverse
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hLate := sharpLateClockSourceSupport_of_carrier D F plans.1 op Y.clock carrier
  exact sharpReturns_of_registeredCalibration D F plans.1 op cal rfl hCal bind link hLate
    (fun t ht => (Z.regularPowers Q ha hb forward inverse t ht).2) reverse

end QG.Scalar.Dynamics.Radiation
