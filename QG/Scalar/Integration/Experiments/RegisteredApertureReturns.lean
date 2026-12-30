import QG.Scalar.Scattering.PairComparison.PairFamily
import QG.Scalar.Dynamics.Radiation.AperturePath
import QG.Scalar.Dynamics.Einstein.MeasuredSteps

/-! Closing-list limits and radiation on the same aperture and registered cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Spectral
open QG.Scalar.Laboratory RegisteredNearby RegisteredSplitting RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Dynamics.Radiation
open private returns_of_priced_factors from QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- The priced factors supply the closing-list laws and low clock limits.
The measured steps on this aperture supply the positive clock paths. -/
theorem aperture_returns
    {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : Aperture.Trial S.fit completedSectors bits widths C)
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
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (particle : ∀ p ≥ (0 : ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p)
    (pay : ∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t)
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
    RadialRegistration.FieldTail Q V binding clock occupied emission →
    RareReturnPrefixSquareFixation F R → Canonical.SharpReturns w e → PhysicalShift w →
    LowClockLimits S.design.windows w e ∧
    (QG.Scalar.Dynamics.Einstein.MeasuredSteps word D F p o → Canonical.Radiation w e) ∧
    VacuumLimits w e (fun L b =>
      Tendsto (fun n => (b n)^2 * (1 + (S.design.windows.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
      PositiveClockPaths S.design.windows e f completedSectors) := by
  intro Q rad P F p o w e f tail square sharp shift
  obtain ⟨vacuum, shifted⟩ := returns_of_priced_factors D S hδ onsets late rotation word prices
    hU cal m k ps G V binding clock occupied emission particle pay tail.place hR tail.low square sharp
  obtain ⟨low, radiation⟩ := shifted shift
  refine ⟨low, ?_, vacuum⟩
  intro steps
  exact radiation (Aperture.paths D S trial hδ onsets rotation word prices hU cal m k ps G
    V binding clock occupied emission pay (fun hs _ => (steps.2 hs).2))

end QG.Scalar.Integration.Marked
