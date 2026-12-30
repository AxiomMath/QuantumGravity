import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledHalfOrder
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledStage
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! The two-date derivative estimate at the marked registration. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Canonical QG.Scalar.Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants operating)

private theorem scheduledClosing_principal_of_low {c : Constants} {x : Realized c}
    {f : Factors x} (fix : ∀ v, finiteCount x 2 v → f.placement v = v)
    (hAssigned : Assigned x f) :
    ExtraRotation.Principal f := by
  refine ⟨?_, rfl, hAssigned.2.1, rfl⟩
  intro v
  apply fix
  unfold finiteCount
  simp only [Nat.cast_ofNat]
  rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rb : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))

local notation "P" => QG.Scalar.Integration.calibratedPrincipal S cal rb (Z.regular Q) V

section Factors

variable
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)

local notation "F" => QG.Scalar.Integration.PrincipalFactors.extend P binding clock occupied emission
local notation "plan" => Prod.fst (QG.Scalar.Integration.registeredPlans F m k)
local notation "stop" => Prod.snd (QG.Scalar.Integration.registeredPlans F m k)
local notation "o" => operating S F ps grants CalibrationFit.final
local notation "x" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem rareReturn_scheduledClosing_factors_halfOrder
    (low : QG.Scalar.Integration.LowSectorIdentities F)
    (hPaid : ∀ t ≥ CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t)
    (hLate : S.design.windows.stage (CellRegion.scale S.blocks.trialPower) < j₀)
    (fix : ∀ v, finiteCount (RadialRegistration.base c) 2 v → V.map v = v)
    {δ : ℝ} (hδ : 0 < δ)
    (hOuter : ∀ v, boundedEnergy (RadialRegistration.base c) δ v → Q.map v = v)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (Twait : ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop) :
    let w := Fields.field (F).finalLaws plan o
    let D := rareReturn_scheduledClosing_gapCut c S.design.windows j₀ Z.window.d
    let hist := closingPulse c Twait z hz
    let hd := closingPulse_closing c Twait z hz
    ∃ E : ℕ → ℝ, subpower atTop scale E 0 ∧ ∀ᶠ n in atTop,
      (x).F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (scale n) -
          rareReturn_filteredPairColumn completedSectors hist hd D (scale n)) (E n/scale n) := by
  intro w D hist hd
  let R := rareReturnRegisteredRadial S rb F rfl plan o
  let q := RadialRegistration.atCut F plan o S.core.fullSignedPackets
  have hcal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rb F plan stop ps grants rfl rfl
  have hPresc := rb.prescription
  obtain ⟨gated⟩ := hPresc.gated
  let G : LowerClockGatedOperator q A R.ϑ R.bands (c.mass * R.M.B) :=
    ⟨gated.op, gated.skew, gated.energy, gated.entry⟩
  have hAssigned : Assigned x f := ((F).finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  have hPlace : ExtraRotation.Principal f := scheduledClosing_principal_of_low fix hAssigned
  have hStage := rareReturn_scheduledClosing_gapCut_threshold Z hLate hPaid
  exact rareReturn_scheduledClosing_selected_halfOrder F plan o R Z hcal G hPresc.rows hPresc.ordinary
    hPresc.half hPresc.shifts Q rfl hPlace low hδ hOuter D rfl rfl rfl
    (rareReturn_scheduledClosing_gapCut_stage c S.design.windows j₀ Z.window.d)
    rareReturn_scheduledClosing_stageThreshold rareReturn_scheduledClosing_stageThreshold_three
    rareReturn_scheduledClosing_stageThreshold_grow hStage z hz hs Twait scale hScale

end Factors

variable
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)} (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)

local notation "F" => M.family H P
local notation "plan" => Prod.fst (QG.Scalar.Integration.registeredPlans F m k)
local notation "stop" => Prod.snd (QG.Scalar.Integration.registeredPlans F m k)
local notation "o" => operating S F ps grants CalibrationFit.final
local notation "x" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- On the original marked final cut, the selected radial prescription and
the two chronological colours give the half-order derivative estimate.
Adding the displayed stage threshold to the cost of radial selection obtains
the budget premise for the same windows. -/
theorem rareReturn_scheduledClosing_low_halfOrder
    (hPaid : ∀ t ≥ CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t)
    (hLate : S.design.windows.stage (CellRegion.scale S.blocks.trialPower) < j₀)
    (fix : ∀ v, finiteCount (RadialRegistration.base c) 2 v → V.map v = v)
    {δ : ℝ} (hδ : 0 < δ)
    (hOuter : ∀ v, boundedEnergy (RadialRegistration.base c) δ v → Q.map v = v)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (Twait : ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop) :
    let w := Fields.field (F).finalLaws plan o
    let D := rareReturn_scheduledClosing_gapCut c S.design.windows j₀ Z.window.d
    let hist := closingPulse c Twait z hz
    let hd := closingPulse_closing c Twait z hz
    ∃ E : ℕ → ℝ, subpower atTop scale E 0 ∧ ∀ᶠ n in atTop,
      (x).F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (scale n) -
          rareReturn_filteredPairColumn completedSectors hist hd D (scale n)) (E n/scale n) := by
  exact rareReturn_scheduledClosing_factors_halfOrder S cal rb Z Q V
    (F).binding (F).clockRotation (F).occupied (F).emission m k ps grants (M.cover H P)
    hPaid hLate fix hδ hOuter z hz hs Twait scale hScale

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The principal enclosure supplies the required two-particle identity. -/
theorem rareReturn_scheduledClosing_marked_halfOrder
    (hPaid : ∀ t ≥ CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t)
    (hLate : S.design.windows.stage (CellRegion.scale S.blocks.trialPower) < j₀)
    {J₀ : ℝ} {clock : Canonical.BH.HighClock x f J₀}
    (enclosure : FieldPrincipalEnclosure clock)
    {δ : ℝ} (hδ : 0 < δ)
    (hOuter : ∀ v, boundedEnergy (RadialRegistration.base c) δ v → Q.map v = v)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (Twait : ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop) :
    let w := Fields.field (F).finalLaws plan o
    let D := rareReturn_scheduledClosing_gapCut c S.design.windows j₀ Z.window.d
    let hist := closingPulse c Twait z hz
    let hd := closingPulse_closing c Twait z hz
    ∃ E : ℕ → ℝ, subpower atTop scale E 0 ∧ ∀ᶠ n in atTop,
      (x).F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (scale n) -
          rareReturn_filteredPairColumn completedSectors hist hd D (scale n)) (E n/scale n) := by
  exact rareReturn_scheduledClosing_low_halfOrder S cal rb Z Q V M H m k ps grants
    hPaid hLate enclosure.low hδ hOuter z hz hs Twait scale hScale

end QG.Scalar.Dynamics.Radiation
