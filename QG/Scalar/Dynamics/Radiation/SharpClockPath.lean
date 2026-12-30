import QG.Scalar.Dynamics.Radiation.ClosingListRadiationReady

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open Einstein QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private broad_gap_active_of_factors from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapActive

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable
    {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits widths C)
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a} (hδ : 0 < δ)
    (onsets : TrialOnsets S.design.windows)
    {motion : Bool → NewtonLocalGroup c} (rotation : NewtonLocalRotation Z motion)
    {first : ℕ} {s : Schedule} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell) (prices : RadiationWordPrices S word onsets)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

include trial hδ rotation prices in
/-- The priced word turns the far steps on the registered slab into a fitted path. -/
private theorem path_of_priced_factors
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (pay : ∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let _w := D.field F p o
    let e := D.background F p o
    let f := D.factors F p o
    ∀ {history response}, closing c history → Canonical.ReturnWave e history response →
    ∀ {L b}, SmallSignal L b →
      BroadFarSteps S.design.windows δ S.blocks.a D.e e f completedSectors L b
        (fun _ _ => True) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        BroadFittedPath e f completedSectors (lateShear c) history (L ∘ φ) (b ∘ φ) := by
  intro Q rad P F p o w e f history response closed hReturn L b hs far
  have hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold
      (S.design.windows.stage l) ≤ l := eventually_atTop.2 ⟨_, pay⟩
  obtain ⟨hSpace, hFirst, _, _, _, _, reach, reachedPrices⟩ := prices
  have gap := BroadTrialReach.gap S word D F p o reach reachedPrices rad hU rfl hδ onsets hs far
  exact broad_gap_active_of_factors S cal rad Z V binding clock occupied emission m k ps G
    D word trial hU rotation hPay onsets hδ hSpace hFirst hs gap closed hReturn

end QG.Scalar.Dynamics.Radiation
