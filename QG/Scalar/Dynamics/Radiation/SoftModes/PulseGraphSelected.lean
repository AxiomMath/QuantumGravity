import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphExit
import QG.Scalar.Dynamics.Radiation.Counting.SelectedInnerMotion

/-! The bounded-count displacement and both graph ranges at the
same installed field, radial product and calibrated comparison. -/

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
set_option maxHeartbeats 640000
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

private theorem pulseWaitTransport_of_registration
    (F : FactorFamily (elementaryBoundary c))
    (hRad : F.radial = RadialRegistration.factor S.core rad)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    {start : ℝ}
    (hCal : let ops := RadialRegistration.operating S.core o
      let p := RadialRegistration.atCut F plan ops S.core.fullSignedPackets
      RadialRegistration.Calibrated p collision (registeredFactors F plan ops) S.design.windows start) :
    let ops := RadialRegistration.operating S.core o
    PulseWaitTransport (registeredFactors F plan ops) completedSectors := by
  intro ops
  let R := rareReturnRegisteredRadial S rad F hRad plan o
  have hGain := rareReturn_registered_radial_lowerGain S rad F hRad plan o
  obtain ⟨d₀,hd₀,hForward,hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator R hGain.2.1
  intro L hL
  exact pulse_wait_transport R completedSectors rfl
    (fun n => hGain.2.2 (loss := 1/2) (by norm_num) (by norm_num) 0 n)
    (rareReturn_registered_upperInsertionGain S rad F hRad plan o)
    hd₀ hForward hReverse (fun n =>
      registeredRadialProduct_power F plan ops R (hGain.1 false) (Nat.cast_nonneg n)) hL

private theorem boundedPulseMotion_of_factors :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    (∀ B₀, PulseContacts cube (RegisteredSplitting.ramp c) (RegisteredSplitting.profile c)
      Z.window completedSectors B₀ →
        PulseCoefficientLimit e Z.window completedSectors B₀ (lateShear c)) →
    BoundedPulseMotion w e f (lateShear c) completedSectors whiteBasis Z.inner.map := by
  intro P F plans op f w e R hR square outer hC
  let x := D.final F plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hWait : PulseWaitTransport f completedSectors := by
    intro L hL
    exact pulseWaitTransport_of_registration S rad F rfl plans.1 (op .final) hCal hL
  have hPrefix : PulseJointFix x completedSectors (pulsePrefix f) :=
    pulseJointFix_finalCut_prefix F plans.1 (op .final) hR square
  have hQ : PulseJointFix x completedSectors Q.map :=
    pulseJointFix_finalCut_outer F plans.1 (op .final) Q.map outer
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hReg : f.regular = Z.inner.map.trans Q.map := rfl
  have hFix (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  intro L b hL hb
  exact boundedPulseMotion_of_coefficient (x := x) (Q := Q.map) (Z := Z.inner.map) w e f (lateShear c) completedSectors whiteBasis rfl
    hAssigned cube (RegisteredSplitting.ramp c) (RegisteredSplitting.profile_spec c).1
    (RegisteredSplitting.profile_edges c).1 (RegisteredSplitting.profile_edges c).2
    Z.window Z.scheduled Z.start Z.rotation hBounds hPrefix hReg
    ⟨Q.forward,Q.backward⟩ hQ hWait hFix hC hL hb

/-- All physical bounded-count prices on the registered slab follow
from the leading signed one-particle limit on its original windows. -/
theorem boundedPulseMotion_of_selected_coefficient :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    (∀ B₀, PulseContacts cube (RegisteredSplitting.ramp c) (RegisteredSplitting.profile c)
      Z.window completedSectors B₀ →
        PulseCoefficientLimit e Z.window completedSectors B₀ (lateShear c)) →
    BoundedPulseMotion w e f (lateShear c) completedSectors whiteBasis Z.inner.map := by
  intro P F
  exact boundedPulseMotion_of_factors S cal rad Z Q V F.binding F.clockRotation
    F.occupied F.emission m k ps G D

end QG.Scalar.Dynamics.Radiation
