import QG.Scalar.Dynamics.Radiation.Counting.SelectedEstimates
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseVacuumSelected

/-! All signed clocks on the bounded-count pulse and the scalar pulse
are paid at the very same marked field and background. -/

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
open private selected_pulse_laws from QG.Scalar.Dynamics.Radiation.Counting.SelectedEstimates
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
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

/-- The inner free-clock motion now suffices for both pulse comparisons.
Keep the strict obstructions, all large-count prices and the original
single classical coefficient on the selected slab. -/
theorem radiation_of_selected_inner_motion (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
    (hWindow : RegisteredContinuation.WindowTests I
      (einsteinEnergyStageCost c (sharpTrueEnergy_paid_marked c ℓ hℓ).choose cost)
      S.design.windows S.blocks.trialPower) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    ∀ {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {b : Radius} {calBody : Body.Calibration b} {M : Body.Assignment f calBody}
    (_bind : Binding M) {table : Canonical.BH.IdleLaw.Table Y}
    {place : Canonical.BH.IdleLaw.Placement M table} {chart : Canonical.BH.IdleLaw.Chart place}
    (_link : Canonical.BH.IdleLaw.Link place chart)
    (_carrier : (registeredLateSourceBlocks D F plans.1 (op .final) Y.clock).OnCarrier V)
    {A₀ A₁ : ℝ} (_ha : 1 ≤ A₀) (_hb : 1 ≤ A₁)
    (_forward : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₀ * (1+t)) (Q.map v))
    (_inverse : ∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
      boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v))
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    ∀ (_hMotion : BoundedPulseMotion w e f (lateShear c) completedSectors whiteBasis Z.inner.map)
      (_hShift : PhysicalShift w),
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    ScalarPulseMotion e (lateShear c) completedSectors whiteBasis Z.inner.map →
    ∀ (_hLarge : ∀ {d}, closing c d →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        ∃ y grad fit, FittedEndpoint e d L b y grad fit ∧
          FittedChargePrices w f completedSectors d L b y grad fit ∧
          RawMomentPrices w f completedSectors d L b y grad fit),
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier A₀ A₁
    ha hb forward inverse reverse motion shift paid late J₀ clock enclosure R hR square outer scalar large
  let x := D.final F plans.1 (op .final)
  have hZ := innerBounds_of_selectedOpening S cal rad Z Q V A H m k ps G D hR square outer
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hFix (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hOrders := (sharpTrueEnergy_paid_marked c ℓ hℓ).choose_spec.2 S hσ I cost hWindow
    cal rad Z Q V A H m k ps G D
  have pulse : PulseComparisons w e := pulseComparisons_of_inner w e f (lateShear c) completedSectors whiteBasis
    rfl hAssigned Z.inner.map hZ hFix (fun t ht => (hOrders t ht.le).2.2.1) motion
  exact selected_pulse_laws S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier ha hb forward inverse reverse pulse shift
    (rare_of_selected_inner_pulses S cal rad Z Q V A H m k ps G D
      paid late enclosure outer pulse shift.bounded hZ scalar) (FittedRegimePrices.of_raw (w := w) (f := f) (e := e) (S := completedSectors) rfl large)

end QG.Scalar.Dynamics.Radiation
