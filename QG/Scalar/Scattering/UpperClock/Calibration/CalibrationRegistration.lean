import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationSelection
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! Physical wave operators at the registered cut. Use the same
identification, packets and signed collision operator at both ends. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical RadialDelay QG.Approximation
open ParticleCalibration

variable {c : Constants} {A : CollisionData}

structure Calibrated {x : Realized c} (q : Packets x) (A : CollisionData)
    (f : Factors x) (W : Windows) (start : ℝ) : Prop extends Installed q A f where
  fixed : ∀ v, Protected x W start v → f.particle v = v ∧ f.particle.symm v = v
  particle : DS.jointPowers x.F f.particle ∧ DS.jointPowers x.F f.particle.symm
  defect : CellFrame.decaysOnFree x (unitaryOp f.particle - 1)
  spectral : ∀ a, Amplitude a → x.energyMap (f.particle (q.single a)) = q.single a
  complete : CompleteWaves q f

variable {W : Windows} {start D : ℝ} {first : ℕ} {T : Table c}
    (C : Calibration c W start D first T)

theorem calibrate (F : FactorFamily (elementaryBoundary c)) (hp : F.particle = C.particle)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) {q : Packets (QG.Scalar.Integration.finalCut F plan o)}
    (h : Installed q A (QG.Scalar.Integration.registeredFactors F plan o)) :
    Calibrated q A (QG.Scalar.Integration.registeredFactors F plan o) W start := by
  have he : (F.particle.map : Unitary (base c).H (base c).H) = C.particle.map :=
    congrArg FactorMap.map hp
  have hd := C.defect
  have hg := C.powers
  rw [← he] at hd hg
  refine ⟨h,?_,hg,hd,radial_single_spectral h.generator rfl h.ends,h.waves hd⟩
  intro v hv
  have hv' := C.fixed (v := v) hv
  rw [← he] at hv'
  exact hv'

/-- Keep the last six maps free for the other constructions. Both
fits already use the chosen radial comparison and the calibration. -/
def family (P R Z V B K O E : FactorMap (elementaryBoundary c)) :
    FactorFamily (elementaryBoundary c) := ⟨P,R,Z,V,B,K,O,E⟩

namespace Selection
variable (S : Selection c A)
local notation "X" => S.core.fullSignedRealization
local notation "V₀" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1200000 in
theorem register (C : Calibration c S.design.windows S.fit.region.carrierStart D
    S.blocks.trialPower T) {U : UpperClock.Data S.design V₀} (b : PhysicalRadialBounds S.low U)
    (Z V B K O E : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family C.particle (RadialRegistration.factor S.core b) Z V B K O E
    let p := QG.Scalar.Integration.registeredPlans F m k
    let ops := operating S.core o
    let q := atCut F p.1 ops S.core.fullSignedPackets
    QG.Scalar.Integration.RegisteredPair F p.1 p.2 ops s ∧
      Calibrated q A (QG.Scalar.Integration.registeredFactors F p.1 ops) S.design.windows S.fit.region.carrierStart := by
  let F := family C.particle (RadialRegistration.factor S.core b) Z V B K O E
  let p := QG.Scalar.Integration.registeredPlans F m k
  exact ⟨QG.Scalar.Integration.registerPair F p.1 p.2 (operating S.core o) s,
    calibrate C F rfl p.1 (operating S.core o)
      (install S.core b S.ceilings S.separation S.deflection F rfl p.1 o)⟩

end Selection

end QG.Scalar.Scattering.RadialRegistration
