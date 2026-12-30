import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRarePhysicalMarked
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledMarked

/-! The oriented pulse on the selected field, with the compensated clock rate explicit. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Spectral QG.Scalar.Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants operating)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)} (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The scheduled derivative and the ordinary carry refer to the same selected
rotation, radial prescription and restricted field. The remaining rate is on
the signed clock relative to the exact carried drift correction. -/
theorem closingList_rareOriented_of_markedClock :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let op := operating S F ps grants CalibrationFit.final
    let x := D.final F plans.1 op
    let w := D.field F plans.1 op
    let e := D.background F plans.1 op
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    S.design.windows.stage (Canonical.CellRegion.scale S.blocks.trialPower) < j₀ →
    ∀ {J₀ : ℝ} {clock : Canonical.BH.HighClock (QG.Scalar.Integration.finalCut F plans.1 op)
        (QG.Scalar.Integration.registeredFactors F plans.1 op) J₀},
    FieldPrincipalEnclosure clock →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    (∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ p ∂volume, completedSectors.wave n v p ≠ 0 →
        (freeTotal c.hbar p).1 ≤ c.mass*a ∧ ∀ i, frequency c (p i) < (a^4)⁻¹) →
      Q.map v = v) →
    ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)), ScalarOnly (amplitude c.hbar z) →
    ∀ {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c t z hz) r),
    ∀ {L b : ℕ → ℝ}, SmallSignal L b → Tendsto (countScale L b) atTop (𝓝 0) →
    (∃ (C : ℝ) (I ε : ℕ → ℝ), subpower atTop L I 0 ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let s := countScale L b n
        let centre := closingList_clockCentre (x := x) (lateShear c) completedSectors z t (L n) (b n)
          (closingList_pulseSingle completedSectors hr.1)
        x.F.energy.graphBound (1/2)
          (closingList_clockResidual w (lateShear c) completedSectors whiteBasis z hz t (L n) (b n) centre)
          (C*s^2 + |I n| * (|b n|/L n + |b n| * s) + |ε n| * (|b n| + |s|))) →
    ClosingListPulseOriented w completedSectors (closingPulse c t z hz) r L b := by
  intro P F plans op x w e hPaid hLate J₀ clock enclosure R hR hSquare hOuter t z hz hzScalar
    r hr L b hsmall hs hClock
  let f := D.factors F plans.1 op
  let gap := rareReturn_scheduledClosing_gapCut c S.design.windows j₀ Z.window.d
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 op
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps grants rfl rfl
  have hAssigned : Assigned x f :=
    (F.finalLaws.registeredAssignment plans.1 op (QG.Scalar.Integration.registeredFactors F plans.1 op) rfl rfl).1.2.2
  have hF : x.F = completedSectors.fock c.hbar := rfl
  have hx : x.θ.boundary = (lateShear c).boundary completedSectors whiteBasis := rfl
  have hOuterCap := rareReturn_outgoing_outer_fixes_low_energy
    (x := RadialRegistration.base c) completedSectors rfl Q.map hOuter (half_lt_self (planck_pos c))
  have hOpen := rareReturn_scheduledClosing_marked_halfOrder S cal rad Z Q V M H m k ps grants
    hPaid hLate enclosure (half_pos (planck_pos c)) hOuterCap z hz hzScalar t L hsmall.1
  have hPrescription : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain S rad F rfl plans.1 op).2.1
  have hCarry := closingList_marked_scaledCarry F plans.1 op hR hSquare cube
    (QG.Scalar.Integration.RegisteredSplitting.ramp c) (QG.Scalar.Integration.RegisteredSplitting.profile_spec c).1
    (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).1 (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).2
    Z.window Z.start Z.scheduled.cap_bound Z.inner.map Q.map Z.rotation rfl hOuter
    hCal.core hCal.generator radial hPrescription
  exact closingList_rareOriented_of_clock hAssigned w (lateShear c) completedSectors whiteBasis hF hx
    e t z hz hzScalar gap hr hsmall hs hCarry hOpen hClock

end QG.Scalar.Dynamics.Radiation
