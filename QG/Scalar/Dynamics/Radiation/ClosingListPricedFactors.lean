import QG.Scalar.Dynamics.Radiation.ClosingListLowClock
import QG.Scalar.Dynamics.Radiation.ClosingListVacuumLimits
import QG.Scalar.Dynamics.Radiation.Counting.LargeVacuumClock
import QG.Scalar.Dynamics.Radiation.SharpClockPath
import QG.Scalar.Dynamics.Radiation.SharpVanishingClock
import QG.Scalar.Dynamics.Radiation.SelectedUpper

/-! Closing lists on the common priced physical word. The vacuum laws
only need the polynomial cost of each graph. The maximal incident
domains use the shifted bound on this same word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Spectral
open Einstein QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private lowClockLimits_of_pulses from QG.Scalar.Dynamics.Radiation.ClosingListLowClock
open private path_of_priced_factors from QG.Scalar.Dynamics.Radiation.SharpClockPath
open private radiation_of_factor_paths from QG.Scalar.Dynamics.Radiation.SelectedUpper
open private clock_fitted_prices vanishing_clock_exit from QG.Scalar.Dynamics.Radiation.SharpVanishingClock
open private selected_coefficient_comparisons from QG.Scalar.Dynamics.Radiation.Counting.SelectedCoefficient

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The two signed high steps are only used on subsequences with a
positive lower bound on the incident squared strength times the stage. -/
def PositiveClockSteps {c : Constants} {X : Realized c}
    (W : Canonical.RadialDelay.Windows) (δ a : ℝ) (e₀ : Canonical.Background (base c))
    (e : Canonical.Background X) (f : Factors X) (T : Sectors X.H) : Prop :=
  ∀ {L b}, SmallSignal L b →
    (∃ ε > (0:ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2 * (1+(W.stage ((L n)^5):ℝ))) →
    BroadFarSteps W δ a e₀ e f T L b (fun _ _ => True)

variable
    {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits widths C)
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a} (hδ : 0 < δ)
    {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (onsets : TrialOnsets S.design.windows)
    (late : S.design.windows.stage (2^S.blocks.trialPower) < j₀)
    {motion : Bool → NewtonLocalGroup c} (rotation : NewtonLocalRotation Z motion)
    {first : ℕ} {s : Schedule} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell) (prices : RadiationWordPrices S word onsets)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {σ : ℝ}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

include trial hδ rotation prices in
private theorem paths_of_steps
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (pay : ∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let e := D.background F p o
    let f := D.factors F p o
    PositiveClockSteps S.design.windows δ S.blocks.a D.e e f completedSectors →
      PositiveClockPaths S.design.windows e f completedSectors := by
  intro Q rad P F p o e f far history response closed hReturn L b hs _ _ hClock
  exact path_of_priced_factors D S trial hδ onsets rotation word prices hU cal m k ps G
    V binding clock occupied emission pay closed hReturn hs (far hs hClock)

include hδ late rotation prices

private theorem returns_of_priced_factors
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p)
    (pay : ∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t)
    (fix : ∀ v, finiteCount (base c) 2 v → V.map v = v)
    {R : ℝ} (hR : 0 < R) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let w := D.field F p o
    let e := D.background F p o
    let f := D.factors F p o
    LowSectorIdentities F → RareReturnPrefixSquareFixation F R → Canonical.SharpReturns w e →
    let high := PositiveClockPaths S.design.windows e f completedSectors
    VacuumLimits w e (fun L b =>
      Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨ high) ∧
    (PhysicalShift w → LowClockLimits S.design.windows w e ∧ (high → Canonical.Radiation w e)) := by
  intro Q rad P F p o w e f low square sharp high
  let x := D.final F p o
  let source := RadialRegistration.atCut F p o S.core.fullSignedPackets
  let pack : Packets x := ⟨source.inject,source.same,source.others,source.measure,source.coarea⟩
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment p o
    (registeredFactors F p o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f := F.controlsAt (cutPowerCore c) o p.registeredApproximation
  obtain ⟨_,hLow⟩ := S.registeredLowIdentity cal rad F.regular F.placement F.binding
    F.clockRotation F.occupied F.emission m k o (operating S F ps G .stopped)
  obtain ⟨pulse,rare⟩ := selected_coefficient_comparisons S cal rad Z Q V binding clock
    occupied emission m k ps G D particle low pay late fix hR square prices.2.2.2.1
    (fun _ hB => pulseCoefficientLimit pack rfl Z.scheduled hB e)
  constructor
  · refine vacuumLimits_of_pulses w e _ (lateShear c) completedSectors whiteBasis
      rfl rfl (f := f) hAssigned hBounds hLow pulse rare ?_
    intro history response closed hReturn L b hs ht regime
    exact vacuumMany_of_clock (W := S.design.windows) w f (lateShear c) completedSectors
      whiteBasis rfl rfl hAssigned hBounds closed hReturn hs ht regime
      (clock_fitted_prices S cal rad Z V binding clock occupied emission m k ps G
        D word rotation hδ pay hR square prices.2.2.1 closed hReturn hs ht)
  intro shift
  constructor
  · refine lowClockLimits_of_pulses S.design.windows w e completedSectors rfl hLow pulse shift rare ?_
    intro history response closed hReturn L b hs ht hClock
    exact vanishing_clock_exit S cal rad Z V binding clock occupied emission m k ps G D word
      rotation hδ particle shift pay hR square prices.2.2.1 closed hReturn hs ht hClock
  intro far
  exact radiation_of_factor_paths S cal rad Z V binding clock occupied emission m k ps G
    D word rotation hδ particle low sharp shift pay late fix hR square prices.2.2.2.1 prices.2.2.1 far

end QG.Scalar.Dynamics.Radiation
