import QG.Scalar.Integration.Operations.RegisteredWavePair
import QG.Scalar.Integration.Calibration.RegisteredSelectedBinding
import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Integration.PairedLimits

/-! The eight maps with the physical Einstein particle calibration and the selected signed
radial core. Both operative laws are chosen on their own rows, after fixing the two
interpolation plans. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open RegisteredEnergyOrigin (Probe Grants operating readings)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    (Z V : FactorMap (elementaryBoundary c))

def calibratedPrincipal : PrincipalFactors c :=
  ⟨cal.particle, RadialRegistration.factor S.core b, Z, V⟩

section WaveConclusion

variable (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m k : ℕ → ℕ}
    (planF : CutPlan F.finalLaws axes m) (planS : CutPlan F.stopLaws axes k)
    (ps : CalibrationFit → List Probe) (G : Grants)

abbrev waveConclusion : Prop :=
  let op := operating S F ps G
  let x := finalCut F planF (op .final)
  let y := stoppedCut F planS (op .stopped)
  let factors₀ := registeredFactors F planF (op .final)
  let pf := RadialRegistration.atCut F planF (op .final) S.core.fullSignedPackets
  let py : Packets y := ⟨pf.inject, pf.same, pf.others, pf.measure, pf.coarea⟩
  RegisteredPair F planF planS (op .final) (op .stopped) ∧
    RadialRegistration.Calibrated pf A factors₀ S.design.windows S.fit.region.carrierStart ∧
    GeneratorLaw py A true ∧ FullCollisionCoreBounds py A ∧
    x.Q.readings = 1 :: readings c (ps .final) [1] ∧
    y.Q.readings = 1 :: readings c (ps .stopped) [1] ∧
    Canonical.NewSupports factors₀ ∧ Canonical.StoppedFit x factors₀ ∧
    Transport.registers x ∧ Transport.registers y

private theorem waveConclusion_of_selection
    (hLow : LowSectorIdentities F)
    (hp : F.particle = cal.particle)
    (hr : F.radial = RadialRegistration.factor S.core b) :
    waveConclusion S F planF planS ps G := by
  obtain ⟨h, hW, hY, hCore, hx, hy, _⟩ :=
    RegisteredEnergyOrigin.waves S F ps planF planS cal b G hp hr
  exact ⟨h, hW, hY, hCore, hx, hy,
    registeredSupports F planF (operating S F ps G .final) hLow, h.stoppedFit, h.registrations⟩

end WaveConclusion

namespace RegisteredOpeningColumns

variable {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "P" => calibratedPrincipal S cal b Z V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => operating S F ps G
local notation "X" => finalCut F p (o CalibrationFit.final)
local notation "Y" => stoppedCut F q (o CalibrationFit.stopped)
local notation "f" => registeredFactors F p (o CalibrationFit.final)

/-- No extra comparison law, seed registration, readings, low support
or signed wave hypothesis is needed for either installed plan. -/
theorem selectedWaves : waveConclusion S F p q ps G :=
  waveConclusion_of_selection S cal b F p q ps G (L.cover H P) rfl rfl

/-- The very same product supplies the two sharp radial estimates
and the physical binding reserve. The two fixation tests are on the
original assigned strip, before opening the requested experiment. -/
theorem selectedReserve
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (QG.Scalar.Binding.BindingVacancyBanks.assignedVacancy X i row 0).reads v → V.map v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (QG.Scalar.Binding.BindingVacancyBanks.assignedVacancy X i row 0).reads v → Z.map v = v) :
    let E := (elementaryBoundary c).boundary.fock.energy
    Canonical.RadialGroup.RadialEnds f ∧
      (∀ e : ℝ, 0 ≤ e → PowerOrderOn E (F).radial.map univ e e ∧
        PowerOrderOn E (F).radial.map.symm univ e e) ∧
      Nonempty (registeredReserveOfPhysicalRows
        (QG.Scalar.Binding.PhysicalBindingFactor.rows D F p (o .final)) hC hτ).BindingData := by
  have hW := (L.selectedWaves S cal b Z V H m k ps G).2.1
  obtain ⟨R, hR⟩ := hW.radial
  exact ⟨hW.ends, fun _ he => registeredRadialProduct_power F p (o .final) R (hR false) he,
    L.binding H P p (o .final) R hC hτ hPlace hReg⟩

end RegisteredOpeningColumns

end QG.Scalar.Integration
