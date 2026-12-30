import QG.Scalar.Integration.Assembly
import QG.Scalar.Integration.Operations.BareLimits
import QG.Scalar.Integration.Charts.Coordinates
import QG.Scalar.Integration.Charts.Frames
import QG.Scalar.Integration.PairedLimits
import QG.Witness.Feedback

/-! Fill the certified fields supplied by a single registered pair. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration
open ScalarModel Canonical Witness Boson QG.Approximation ScalarModel.BH ScalarModel.Null

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert}
    {d : ScalarChoices (finalCut F p o)}

/-- The assignments, both cuts and the low-sector support tests use the same
eight factors. The remaining promises concern the physical choices. -/
theorem RegisteredPair.fixedForChoice (h : RegisteredPair F p q o s)
    (hFactors : d.factors = registeredFactors F p o) (hSupports : LowSectorIdentities F)
    (hGm : d.Gm = c.G) (hWidths : widths d.collapse)
    (hLoads : BH.FixedWidthList.loads d.fixedWidths d.field)
    (hCentres : BH.protectedCentres d.field d.background d.threshold)
    (hReadings : regularReadings d) (hSharp : sharpPrices (finalCut F p o) d.calibration)
    (hHard : hardPrices (finalCut F p o) d.calibration)
    (hSelector : BH.selectorLaw d.collapse.clock)
    (hExhausts : BH.Late.exhausts d.collapse.designs d.late)
    (hBlend : ∀ᶠ R in atTop, (d.late R).β = d.collapse.designs.pressureSteps.inner) :
    Fixed d := by
  refine fixed d ?_ ?_ hGm hWidths hLoads hCentres hReadings hSharp hHard hSelector ?_ ?_
    hExhausts hBlend
  · rw [hFactors]
    exact h.1.2.2
  · rw [hFactors]
    exact h.stoppedFit
  · rw [hFactors]
    exact h.2.1
  · rw [hFactors]
    exact registeredSupports F p o hSupports

theorem principalOfPlacement (x : Realized c) (f : Factors x)
    (hAssigned : Assigned x f)
    (hPlacement : ∀ v, f.placement (x.F.number.P (Set.Iic 2) v) =
      x.F.number.P (Set.Iic 2) v) : ExtraRotation.Principal f :=
  ⟨hPlacement, rfl, hAssigned.2.1, rfl⟩

/-- Carry the verified continuum and transport fields into the certified
constructor at the same realization, choices and installed grants. -/
theorem RegisteredPair.onScalar (h : RegisteredPair F p q o s)
    (hFixed : Fixed d)
    (hTransitions : o.transitions = {A | Transport.overlap A})
    (hLinearizes : Linearizes d.background d.tangent)
    (hDescent : ProperChange.Descent d.background)
    (hDynamics : DynamicsClause d)
    (hExperiments : ExperimentClause d)
    (hCollapse : CollapseClause d)
    (hStates : StatesClause d)
    (hDriven : DrivenClause d)
    (hIdle : IdleClause d)
    (hIncident : d.incidents.onOccupation d.A d.radius)
    (hPressure : ReachedInverse.pressureWithOccupation (a := d.incidents) d.A)
    (hOperated : OperatedLimits.Installed d.rule)
    (hRadial : RadialGroup.RadialEnds d.factors)
    (hPlacement : ∀ v, d.factors.placement ((finalCut F p o).F.number.P (Set.Iic 2) v) =
      (finalCut F p o).F.number.P (Set.Iic 2) v) :
    OnScalar d := by
  obtain ⟨ht, hp, hs, hg, hc⟩ := coordinateFields hTransitions hLinearizes
  exact assemble d hFixed (continuum d h.fits.1 hFixed.1) hDynamics hExperiments
    hCollapse hStates hDriven hIdle hIncident hPressure ht (Witness.feedback _) h.registrations.1
    (measuredCut F.finalLaws p o) hOperated (nativeBareOfFit h.fits.1 d.collapse) hRadial
    (principalOfPlacement _ d.factors hFixed.1 hPlacement) (transportedFromSolution _)
    hp hs hg hDescent hc

end QG.Scalar.Integration
