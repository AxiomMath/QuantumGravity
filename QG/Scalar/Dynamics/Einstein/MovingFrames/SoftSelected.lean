import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingSelected
import QG.Scalar.Dynamics.Einstein.Opening.SoftParticle
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClock
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredGain
import QG.Scalar.Integration.Placement.RegisteredRadialGraph

/-! The soft particle price and upper-return endpoint bounds for the selected radial product. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Approximation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)

set_option backward.isDefEq.respectTransparency false in
theorem soft_prices_factors
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
    ResponseSoftClock f completedSectors S.design.windows.stage ∧
    SoftParticlePrice f completedSectors S.design.windows.stage ∧ R.EndGraphBounds false := by
  intro P F plans o x f R
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 o
  obtain ⟨d, hd, hForward, hReverse⟩ :=
    Radiation.closingList_registered_radial_homogeneous hCal.core hCal.generator R hGain.2.1
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o plans.1.registeredApproximation
  have low (loss : ℝ) (hl : 0 < loss) (hu : loss < 1) (j : ℕ) :
      AppliedLowerGain R completedSectors loss 0 j :=
    hGain.2.2 (loss := loss) hl hu 0 j
  have upper := rareReturn_registered_upperInsertionGain S rad F rfl plans.1 o
  have orders (j : ℕ) := QG.Scalar.Integration.registeredRadialProduct_power F plans.1 (RadialRegistration.operating S.core o)
    R (hGain.1 false) (Nat.cast_nonneg j)
  have control := (hBounds f.radial (by simp)).1
  exact ⟨response_soft_clock R completedSectors rfl control low upper hd hForward hReverse orders,
    softParticlePrice_of_radial R completedSectors rfl control low upper hd hForward hReverse orders,
    hGain.1 false⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected calibration supplies the soft comparison and the endpoint graph bounds
on the same installed radial product. -/
theorem soft_prices_selected {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
    ResponseSoftClock f completedSectors S.design.windows.stage ∧
    SoftParticlePrice f completedSectors S.design.windows.stage ∧ R.EndGraphBounds false := by
  intro P F plans o x f R
  exact soft_prices_factors D S cal rad Z F.binding F.clockRotation F.occupied F.emission Q V m k ps G

set_option backward.isDefEq.respectTransparency false in
theorem softParticlePrice_selected {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
    SoftParticlePrice f completedSectors S.design.windows.stage ∧ R.EndGraphBounds false :=
  (soft_prices_selected D S cal rad Z M H Q V m k ps G).2

end QG.Scalar.Dynamics.Einstein
