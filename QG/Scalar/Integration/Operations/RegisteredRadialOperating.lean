import QG.Scalar.Geometry.Normalization.PriorRecipe
import QG.Scalar.Scattering.Radial.RadialSelection

/-! Register the radial selection with the two ordered calibrations and the two request
rules on the common factor family. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation QG.Scalar.Geometry QG.Scalar.Scattering

variable {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (R : PriorRecipe c)
    (available : CalibrationFit → Request completedHilbert → Bool)
    (tests : ∀ side, R.tests side)

/-- Both sides use the comparison of the selected signed core, with their
own ordered calibration and request availability. -/
def registeredRadialOperating (side : CalibrationFit) : OperatingData completedHilbert :=
  R.operating side S.core.fullSignedComparisonData (fun _ _ => rfl) (fun _ _ _ => rfl)
    (available side) (tests side)

/-- The installation keeps the comparison already chosen by the recipe. -/
theorem registeredRadialOperating_install_eq (side : CalibrationFit) :
    RadialRegistration.operating S.core (registeredRadialOperating S R available tests side) =
      registeredRadialOperating S R available tests side :=
  rfl

variable {P : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan R.factors.finalLaws P m) (q : CutPlan R.factors.stopLaws P k)

/-- The stopped cut uses the original signed packet columns and conserving
shell measures. -/
def registeredRadialStoppedPackets :
    Packets (stoppedCut R.factors q (registeredRadialOperating S R available tests .stopped)) :=
  ⟨S.core.fullSignedPackets.inject, S.core.fullSignedPackets.same, S.core.fullSignedPackets.others,
    S.core.fullSignedPackets.measure, S.core.fullSignedPackets.coarea⟩

set_option maxHeartbeats 800000 in
/-- On a recipe with the selected radial factor, register both actual cuts. The final cut
has the full radial installation, and the stopped cut has the same full signed generator
and ordinary core bounds. -/
theorem registeredRadialOperatingPair
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (hRadial : R.factors.radial = RadialRegistration.factor S.core b) :
    let o := registeredRadialOperating S R available tests
    let x := finalCut R.factors p (o .final)
    let y := stoppedCut R.factors q (o .stopped)
    let pf := RadialRegistration.atCut R.factors p (o .final) S.core.fullSignedPackets
    let ps := registeredRadialStoppedPackets S R available tests q
    RegisteredPair R.factors p q (o .final) (o .stopped) ∧
      RadialRegistration.Installed pf A (registeredFactors R.factors p (o .final)) ∧
      GeneratorLaw ps A true ∧ FullCollisionCoreBounds ps A ∧
      x.θ.comparison = S.core.fullSignedComparisonData ∧
      y.θ.comparison = S.core.fullSignedComparisonData ∧
      x.θ.calibrate = R.installedRows .final ∧ y.θ.calibrate = R.installedRows .stopped ∧
      x.Q.readings = R.readings .final ∧ y.Q.readings = R.readings .stopped ∧
      x.θ.identify = R.identification .final ∧ y.θ.identify = R.identification .stopped ∧
      x.θ.classical.transitions = {a | Transport.overlap a} ∧
      y.θ.classical.transitions = {a | Transport.overlap a} ∧
      x.θ.available = available .final ∧ y.θ.available = available .stopped ∧
      (∀ r, x.Q.operation r = if available .final r then some r.proposed else none) ∧
      (∀ r, y.Q.operation r = if available .stopped r then some r.proposed else none) := by
  intro o x y pf ps
  have hInstalled : RadialRegistration.Installed pf A (registeredFactors R.factors p (o .final)) :=
    RadialRegistration.install S.core b S.ceilings S.separation S.deflection
      R.factors hRadial p (o .final)
  obtain ⟨hCalF, hReadF, hCalS, hReadS, hIdF, hIdS⟩ :=
    R.registered_readings p q (fun _ => S.core.fullSignedComparisonData)
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) available tests
  exact ⟨registerPair R.factors p q (o .final) (o .stopped),
    hInstalled, S.core.fullSignedRealization_generator,
    ⟨S.core.ratio_eq, S.core.mark_radius, S.core.integrable_ordinary, S.core.ordinary_bound⟩,
    rfl, rfl, hCalF, hCalS, hReadF, hReadS, hIdF, hIdS,
    rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end QG.Scalar.Integration
