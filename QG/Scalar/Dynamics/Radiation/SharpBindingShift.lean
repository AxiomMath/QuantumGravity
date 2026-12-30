import QG.Scalar.Dynamics.Radiation.Shifts.ShiftWord
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

/-! The physical shifted exit for the registered cut with binding alone. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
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
    (T : QG.Scalar.Binding.PrivateBinding.Table W N)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

/-- Identity placement reduces the late shift estimates to those of the marked binding. -/
theorem physicalShift_of_binding_only
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) V V V
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let w := D.field F plans.1 (op .final)
    V.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
    ∀ {B K : ℝ}, RegisteredSplitting.OuterBands c B K Q.map →
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular Q).map else (Z.regular Q).map.symm)) →
    ∀ R : ShiftRows c, R.Enclosed → R.Both V.map F.binding.map → PhysicalShift w := by
  intro P F plans op w hId B K bands motion R hr hBind
  let o := RadialRegistration.operating S.core (op .final)
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)
  have hReg := Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K) bands.affine bands.inverse.affine
  have hLate : ∀ X ∈ [F.emission.map,F.occupied.map,F.clockRotation.map], X = F.placement.map := by
    intro X hX
    change X ∈ [V.map,V.map,V.map] at hX
    change X = V.map
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hX
  intro h hh
  exact hr.physical_binding_only F plans.1 o radial
    (fun _ hp => registeredRadialProduct_power F plans.1 o radial (hGain.1 false) hp.le)
    (fun j hj => hReg j hj.le) (fun j hj => particle j hj.le) motion
    hId hLate hBind (Fields.field F.finalLaws plans.1 o) hh

end QG.Scalar.Dynamics.Radiation
