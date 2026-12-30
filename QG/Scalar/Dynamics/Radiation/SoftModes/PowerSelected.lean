import QG.Scalar.Dynamics.Radiation.SoftModes.PowerHistory
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphSelected
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseClassicalLimit

/-! Power-small divergent returns at the common calibrated registration. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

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
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

private theorem powerHistory_of_factors :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    PowerPlacementFix (base c) S.design.windows Q.map →
    ∀ {h r}, closing c h → Canonical.ReturnWave e h r →
    ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
    ∀ d : ℕ, 128 ≤ d → (∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/d)) →
      let fit := fun (_ : ℝ) (z : Amp) => (normAmp z)^2
      ∃ y, FittedEndpoint e h L b y y fit ∧
        FittedChargePrices w f completedSectors h L b y y fit ∧
        FittedMomentPrices w f completedSectors h L b y y fit := by
  intro P F plans op f w e R hR square outer h r hh hr L b hsmall hs d hd hb
  -- The radial data are indexed by the original registration. Restriction
  -- keeps the actions, the regular starts and the entire return trajectory.
  let o := RadialRegistration.operating S.core (op .final)
  let x := finalCut F plans.1 o
  let f₀ := registeredFactors F plans.1 o
  let w₀ := Fields.field F.finalLaws plans.1 o
  let pack := RadialRegistration.atCut F plans.1 o S.core.fullSignedPackets
  have hr₀ : Canonical.ReturnWave (x := x) D.e h r := hr
  obtain ⟨B₀,hB⟩ := pulseContacts_exists cube (RegisteredSplitting.ramp c)
    (RegisteredSplitting.profile_spec c).1 (RegisteredSplitting.profile_edges c).1
    (RegisteredSplitting.profile_edges c).2 Z.window completedSectors
  have hC := pulseCoefficientLimit pack rfl Z.scheduled hB D.e
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  obtain ⟨d₀,hd₀,hForward,hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hGain.2.1
  have hFix (v : x.H.E) (hv : boundedEnergy x 1 v) : f₀.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hAssigned : Assigned x f₀ := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f₀ :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hPrefix : PowerPlacementFix x S.design.windows (pulsePrefix f₀) :=
    PowerPlacementFix.of_square hR square
  have hOuter : PowerPlacementFix x S.design.windows Q.map := outer
  have hControl := (hBounds f₀.radial (by simp)).1
  exact powerHistory_fitted_prices (x := x) (Q := Q.map) (Z := Z.inner.map) w₀ D.e cube
    (RegisteredSplitting.ramp c) (RegisteredSplitting.profile_spec c).1
    (RegisteredSplitting.profile_edges c).1 (RegisteredSplitting.profile_edges c).2
    Z.scheduled Z.start (lateShear c) completedSectors whiteBasis rfl Z.rotation
    hBounds hPrefix rfl ⟨Q.forward,Q.backward⟩ hOuter radial hControl
    (fun loss hl hl' i => hGain.2.2 (loss := loss) hl hl' 0 i)
    (rareReturn_registered_upperInsertionGain S rad F rfl plans.1 (op .final))
    hd₀ hForward hReverse (fun i => registeredRadialProduct_power F plans.1 o
      radial (hGain.1 false) (Nat.cast_nonneg i)) rfl hAssigned hFix hB hC hh hr₀ hsmall hs d hd hb

/-- Both fitted prices at the factors, before deciding the last divergent-count
subsequence. -/
theorem powerHistory_of_selected :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    PowerPlacementFix (base c) S.design.windows Q.map →
    ∀ {h r}, closing c h → Canonical.ReturnWave e h r →
    ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
    ∀ d : ℕ, 128 ≤ d → (∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/d)) →
      let fit := fun (_ : ℝ) (z : Amp) => (normAmp z)^2
      ∃ y, FittedEndpoint e h L b y y fit ∧
        FittedChargePrices w f completedSectors h L b y y fit ∧
        FittedMomentPrices w f completedSectors h L b y y fit := by
  intro P F
  exact powerHistory_of_factors S cal rad Z Q V F.binding F.clockRotation
    F.occupied F.emission m k ps G D

end QG.Scalar.Dynamics.Radiation
