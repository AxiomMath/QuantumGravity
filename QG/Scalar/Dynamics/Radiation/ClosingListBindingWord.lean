import QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpMounted
import QG.Scalar.Dynamics.Radiation.SharpBindingShift
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowRate

/-! Radiation on the physical word with binding as the only late action. -/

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
open private paths_of_steps returns_of_priced_factors from QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors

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
    {E : ScheduleInputs} {rate ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (windows : WindowTests E (newtonWindowCost
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_particle c ℓ hℓ).choose
        rareReturn_scheduledClosing_stageThreshold) rate) S.design.windows S.blocks.trialPower)
    (onsets : TrialOnsets S.design.windows)
    (late : S.design.windows.stage (2^S.blocks.trialPower) < j₀)
    {motion : Bool → NewtonLocalGroup c} (rotation : NewtonLocalRotation Z motion)
    {N first : ℕ} {s : Schedule} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell) (prices : RadiationWordPrices S word onsets)
    {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

include hδ windows late rotation prices hσ

/-- The marked binding supplies the sharp returns and physical shift on the priced word. -/
theorem radiation_of_binding_paths
    (I : FactorMap (elementaryBoundary c))
    (hId : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (regular : RegisteredHead.OnStrips (base c) N
      (Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R)).map)
    {R : ℝ} (hR : 0 < R) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let w := D.field F p o
    let e := D.background F p o
    let f := D.factors F p o
    LowSectorIdentities F → RareReturnPrefixSquareFixation F R →
    ∀ rows : ShiftRows c, rows.Enclosed → rows.Both I.map F.binding.map →
    Canonical.SharpReturns w e ∧ LowClockLimits S.design.windows w e ∧
    (PositiveClockPaths S.design.windows e f completedSectors → Canonical.Radiation w e) := by
  intro Q rad P F p o w e f low square rows hr hBind
  have paid := (newton_window_rate windows).1
  have particle := (sharpTrueEnergy_paid_particle c ℓ hℓ).choose_spec.2 σ hσ E
    rareReturn_scheduledClosing_stageThreshold paid cal
  have pay (t : ℝ) (ht : Canonical.CellRegion.scale S.blocks.trialPower ≤ t) :
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t :=
    (le_max_left _ _).trans (paid t ht).1
  have fix (v : completedHilbert.E) : I.map v = v :=
    congrArg (fun U => U v) hId
  have sharp := sharpReturns_of_binding_only S cal rad Z Q I T m k ps G D hId word.bands regular
  have shift : PhysicalShift w := physicalShift_of_binding_only S cal rad Z Q I T m k ps G D particle hId
    word.bands prices.2.2.2.2.1 rows hr hBind
  refine ⟨sharp, ?_⟩
  exact (returns_of_priced_factors D S hδ onsets late rotation word prices hU
    cal m k ps G I (QG.Scalar.Binding.PrivateBinding.bind T) I I I particle pay (fun v _ => fix v)
    hR low square sharp).2 shift

include trial in
/-- Apply the reached path theorem to the actual installed trial. -/
theorem radiation_of_binding_only
    (I : FactorMap (elementaryBoundary c))
    (hId : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (regular : RegisteredHead.OnStrips (base c) N
      (Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R)).map)
    {R : ℝ} (hR : 0 < R) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let w := D.field F p o
    let e := D.background F p o
    let f := D.factors F p o
    LowSectorIdentities F → RareReturnPrefixSquareFixation F R →
    ∀ rows : ShiftRows c, rows.Enclosed → rows.Both I.map F.binding.map →
    Canonical.SharpReturns w e ∧ LowClockLimits S.design.windows w e ∧
    ((∀ {L b}, SmallSignal L b →
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
          ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        BroadFarSteps S.design.windows δ S.blocks.a D.e e f completedSectors L b
          (fun _ _ => True)) →
      Canonical.Radiation w e) := by
  intro Q rad P F p o w e f low square rows hr hBind
  obtain ⟨sharp,lower,radiation⟩ := radiation_of_binding_paths D S hδ windows onsets late rotation
    word prices T hU hσ cal m k ps G I hId regular hR low square rows hr hBind
  refine ⟨sharp,lower,?_⟩
  intro far
  exact radiation (paths_of_steps D S trial hδ onsets rotation word prices hU cal m k ps G
    I (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    (fun t ht => (le_max_left _ _).trans ((newton_window_rate windows).1 t ht).1) far)

end QG.Scalar.Dynamics.Radiation
