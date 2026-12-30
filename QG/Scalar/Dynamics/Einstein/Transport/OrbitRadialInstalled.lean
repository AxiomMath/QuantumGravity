import QG.Scalar.Dynamics.Einstein.Transport.OrbitBand
import QG.Scalar.Dynamics.Einstein.Transport.OrbitConeFlight

/-! The cone flight and first graph orders on the selected radial installation. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Approximation Radiation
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
theorem orbit_radial_factors
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : QG.Scalar.Integration.RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit)
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    OrbitConeFlight f completedSectors S.design.windows ∧
      (QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 ∧
        QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ 1 1) := by
  intro P F plans o x f
  constructor
  · exact orbit_cone_selected S trial D F plans.1 o rad hU rfl
  · let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
    have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 o
    exact QG.Scalar.Integration.registeredRadialProduct_power F plans.1 (RadialRegistration.operating S.core o)
      R (hGain.1 false) (show (0 : ℝ) ≤ 1 by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The selected slab supplies the cone flight and both first graph orders on its installed radial product. -/
theorem orbit_radial_installed {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : QG.Scalar.Integration.RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit)
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    OrbitConeFlight f completedSectors S.design.windows ∧
      (QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 ∧
        QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ 1 1) := by
  intro P F plans o x f
  exact orbit_radial_factors D S cal rad Z trial hU F.binding F.clockRotation F.occupied F.emission
    Q V m k ps G

end QG.Scalar.Dynamics.Einstein
