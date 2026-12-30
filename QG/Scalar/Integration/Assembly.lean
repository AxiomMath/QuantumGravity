import QG.Canonical.Joint

/-! The certified clauses are joined at one already selected realization,
one choice record and its fixed admission rule. -/

noncomputable section
open Filter
namespace QG.Scalar.Integration
open ScalarModel Canonical ScalarModel.BH ScalarModel.Null

variable {c : Constants} {x : Realized c} (d : ScalarChoices x)

theorem fixed
    (assigned : Assigned x d.factors) (stopped : StoppedFit x d.factors)
    (newton : d.Gm = c.G) (widthsFit : widths d.collapse)
    (loads : BH.FixedWidthList.loads d.fixedWidths d.field)
    (centres : BH.protectedCentres d.field d.background d.threshold)
    (readings : regularReadings d) (sharp : sharpPrices x d.calibration)
    (hard : hardPrices x d.calibration) (selector : BH.selectorLaw d.collapse.clock)
    (bounds : FactorBounds d.factors) (supports : NewSupports d.factors)
    (exhausts : BH.Late.exhausts d.collapse.designs d.late)
    (blend : ∀ᶠ R in atTop, (d.late R).β = d.collapse.designs.pressureSteps.inner) :
    Fixed d :=
  ⟨assigned, stopped, newton, widthsFit, loads, centres, readings, sharp, hard,
    selector, bounds, supports, exhausts, blend⟩

theorem continuum
    (fit : FullFit x.Q.cutoff x.C x.Q.embed) (assigned : Assigned x d.factors) :
    ContinuumClause d :=
  (continuumIff d).mpr ⟨fit, assigned⟩

theorem dynamics
    (motion : EinsteinLimit d.field d.background d.tangent)
    (radiation : Radiation d.field d.background)
    (scattering : RadialAssignment.Selected d.field d.factors) :
    DynamicsClause d :=
  ⟨motion, radiation, scattering⟩

theorem experiments
    (lab : NativeLab.Laboratory d.field d.rule)
    (newton : NewtonAccess.Grants d.rule d.field)
    (paths : PathAccess.Experiment d.rule d.field d.Gm)
    (slope : AreaSlope d.field d.background d.Gm)
    (pilot : Pilot d.field d.background d.tangent)
    (boundary : Boundary d.field d.background d.tangent)
    (oneDate : OneDate d.field d.background d.tangent)
    (ports : suppliedPorts d) :
    ExperimentClause d :=
  ⟨⟨lab, ⟨newton, paths⟩, slope, pilot⟩, boundary, oneDate, ports⟩

theorem collapse
    (admitted : onceAdmitted d.collapse) (loss : MassLoss d.collapse)
    (purification : Purification d.A d.radius)
    (grants : WriteAccess.Grants d.rule d.A d.radius) :
    CollapseClause d :=
  ⟨admitted, loss, purification, grants⟩

theorem states
    (microstates : Microstates d.A d.radius d.calibration d.background d.tangent d.reserve)
    (receipt : BH.Body.Receipt d.collapse d.calibration d.rule) :
    StatesClause d :=
  ⟨microstates, receipt⟩

theorem assemble
    (choices : Fixed d) (continuum : ContinuumClause d) (dynamics : DynamicsClause d)
    (experiments : ExperimentClause d) (collapse : CollapseClause d) (states : StatesClause d)
    (driven : DrivenClause d) (idle : IdleClause d)
    (incident : d.incidents.onOccupation d.A d.radius)
    (pressure : ReachedInverse.pressureWithOccupation (a := d.incidents) d.A)
    (transport : Admission.compatible x) (feedback : Transport.adaptive x.H)
    (registered : Transport.registers x) (measured : RecordMasks.Measured x)
    (operated : OperatedLimits.Installed d.rule) (bare : NativeBare.OnSystem d.collapse)
    (radialEnds : RadialGroup.RadialEnds d.factors) (rotation : ExtraRotation.Principal d.factors)
    (frames : Transport.transported x) (reindex : Transport.passive x)
    (coordinates : Section.OnSections d.background d.tangent)
    (proper : ProperChange.Transport d.background) (descent : ProperChange.Descent d.background)
    (calibration : Transport.priorInvariant) :
    OnScalar d where
  choices := choices
  continuum := continuum
  dynamics := dynamics
  experiments := experiments
  collapse := collapse
  states := states
  driven := driven
  idle := idle
  incident := incident
  reachedPressure := pressure
  transport := transport
  feedback := feedback
  registered := registered
  measured := measured
  operated := operated
  bare := bare
  radialEnds := radialEnds
  rotation := rotation
  frames := frames
  reindex := reindex
  coordinates := coordinates
  proper := proper
  descent := descent
  calibration := calibration

end QG.Scalar.Integration
