import QG.Scalar.Dynamics.Radiation.Counting.SelectedPower
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSelected
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFitted

/-! Radiation at the registered field from the marked shift tests and
the individual comparisons on the fitted paths. -/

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

/-- The canonical conclusion from installed rows and the inverse-subpower
moving paths. The enclosures are tested on the original marked chains. -/
theorem radiation_of_selected_enclosed (hσ : 0 ≤ σ) (I : ScheduleInputs) (cost : ℕ → ℝ)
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
    {B K : ℝ} (_bands : RegisteredSplitting.OuterBands c B K Q.map)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E₀ V.map.symm univ (t+η) t),
    (∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular Q).map else (Z.regular Q).map.symm)) →
    PrincipalImpulses c P.field.map (lateShear c) whiteBasis →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (finalCut F plans.1 (op .final))
        (registeredFactors F plans.1 (op .final)) J₀}
      (E : FieldPrincipalEnclosure clock) (rows : ShiftRows c),
    rows.Enclosed → rows.MarkedWindows A V.map →
    (∀ v ∈ E.generators, Canonical.BodyPlacement.Supported (base c) v rows.low) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors a v →
      Q.map v = v) →
    PowerPlacementFix (base c) S.design.windows Q.map →
    (∀ {d}, closing c d → ∀ {L b}, SmallSignal L b →
      Tendsto (countScale L b) atTop atTop → subpower atTop L (fun n => |b n|⁻¹) 0 →
        BroadFittedPath e f completedSectors (lateShear c) d L b) →
    Canonical.Radiation w e := by
  intro P F plans op f w e J barrier Y b calBody M bind table place chart link carrier B K
    bands reverse motion impulse paid late J₀ clock E rows hr levels generators R hR square
    outer power broad
  have shift : PhysicalShift w :=
    physicalShift_of_selected S cal rad Z Q V A H m k ps G D hσ I cost hWindow
      bands motion impulse E rows hr levels generators
  refine radiation_of_selected_power S cal rad Z Q V A H m k ps G D hσ I cost hWindow
    bind link carrier bands reverse shift paid late E hR square outer power ?_
  intro d r hd hr L b hs ht hb
  let x := D.final F plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hPart (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  exact BroadFittedPath.prices (x := x) (e := e) w (lateShear c) completedSectors whiteBasis
    rfl hAssigned hBounds hR square hPart hd hr hs ht hb (broad hd hs ht hb)

end QG.Scalar.Dynamics.Radiation
