import QG.Scalar.Dynamics.Radiation.Shifts.ShiftWord
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftMarked
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerSelected
import QG.Scalar.Dynamics.Radiation.Counting.SharpTrueEnergyMarked
import QG.Scalar.Dynamics.Radiation.Counting.SharpSelectedReturns

/-! The shifted physical exit on the same registered cut used for
sharpness and for the two charge limits. -/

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
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

/-- The only impulse estimate before the additional identifications is the one-letter
integer-order specialization of the Volume I import. The six chains use the enclosures of
`sp:II:price-conditions`. -/
theorem physicalShift_of_marked (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let w := D.field F plans.1 (op .final)
    ∀ {B K : ℝ}, RegisteredSplitting.OuterBands c B K Q.map →
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular Q).map else (Z.regular Q).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    ∀ R : ShiftRows c, R.Enclosed → R.MarkedWindows A V.map →
    (∀ v, Canonical.BodyPlacement.Supported (base c) v (fun n u σ => ¬ R.low n u σ) →
      V.map v = v) →
    PhysicalShift w := by
  intro P F plans op w B K bands motion impulse R hr levels hFix
  let o := RadialRegistration.operating S.core (op .final)
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)
  have hOrders := (sharpTrueEnergy_paid_marked c ℓ hℓ).choose_spec.2 S hσ I cost hWindow
    cal rad Z Q V A H m k ps G D
  have hReg := Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K) bands.affine bands.inverse.affine
  intro h hh
  exact hr.physical F plans.1 o radial
    (fun _ hp => registeredRadialProduct_power F plans.1 o radial (hGain.1 false) hp.le)
    (fun j hj => hReg j hj.le) (fun j hj => (hOrders j hj.le).2.2)
    motion (levels.letters hr H P) hFix impulse (Fields.field F.finalLaws plans.1 o) hh

/-- The enclosure generators imply fixation off the low rows. -/
theorem physicalShift_of_selected (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let w := D.field F plans.1 (op .final)
    ∀ {B K : ℝ}, RegisteredSplitting.OuterBands c B K Q.map →
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular Q).map else (Z.regular Q).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    ∀ {J : ℝ} {d : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
      (registeredFactors F plans.1 (op .final)) J} (E : FieldPrincipalEnclosure d)
      (R : ShiftRows c), R.Enclosed → R.MarkedWindows A V.map →
    (∀ v ∈ E.generators, Canonical.BodyPlacement.Supported (base c) v R.low) →
    PhysicalShift w := by
  intro P F plans op w B K bands motion impulse J d E R hr levels generators
  exact physicalShift_of_marked S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bands motion impulse R hr levels (hr.fix E generators)

end QG.Scalar.Dynamics.Radiation
