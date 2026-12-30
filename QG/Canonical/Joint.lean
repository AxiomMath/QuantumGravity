import QG.Canonical.Returns
import QG.ScalarModel.BlackHoles.LaunchList
import QG.ScalarModel.PassiveChanges
import QG.Canonical.PartialSection
import QG.Canonical.ProperChange
import QG.ScalarModel.FrameChanges
import QG.ScalarModel.RegisteredArray
import QG.Canonical.OperatedLimits
import QG.Canonical.BlackHoles.CalibratedMean
import QG.Canonical.BlackHoles.Centres
import QG.Canonical.FactorBounds
import QG.Canonical.RadialGroup
import QG.Canonical.BlackHoles.ClockRun
import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.Powered
import QG.Canonical.BlackHoles.ResidualSlots
import QG.Canonical.BlackHoles.ReachedInverse
import QG.Canonical.RadialAssignment
import QG.Canonical.Gate
import QG.Canonical.CommonAdmission
import QG.Canonical.BlackHoles.NativeBare
import QG.Canonical.NativeLab
import QG.Canonical.NewtonAccess
import QG.Canonical.PathAccess
import QG.Canonical.BlackHoles.WriteAccess
import QG.Canonical.NativeNetwork
import QG.Construction.Assignment

/-! Shared choices for Theorem 16. Fix the comparison, clock and both assignments for one
physical scalar pair before specifying the experiments. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.Canonical
open ScalarModel

open scoped Classical

open ScalarModel.BH ScalarModel.Null
variable {c : Constants} {x : Realized c}

/-- The auxiliary comparison has its own fit and identity injections.
Access for each stopped experiment is a further construction obligation. -/
def StoppedFit (x : Realized c) (f : Factors x) :=
  ∃ (y : Realized c) (U : Unitary y.H x.H), StoppedComparison x y f U ∧
    IdentityInjections y ∧ (∀ t v, U (y.wait t v) = x.wait t (U v)) ∧
    ∀ v, U (y.J.symm v) = f.stopped.symm (U v)

theorem StoppedFit.comparison {f : Factors x} (h : StoppedFit x f) : afterAssignment x f := by
  obtain ⟨y, U, fit, _, wait, fields⟩ := h
  exact ⟨y, U, fit, wait, fields⟩

/-- The trigger is admitted on the same installation that delivers the prints. -/
def Experiments (rule : Admission.Rule x) (w : Field x) (e : Background x) (S : History → Tangent) (Gm : ℝ) :=
  NativeLab.Laboratory w rule ∧ (NewtonAccess.Grants rule w ∧ PathAccess.Experiment rule w Gm) ∧
    AreaSlope w e Gm ∧ Pilot w e S

structure ScalarChoices (x : Realized c) where
  rule : Admission.Rule x
  field : Field x
  factors : Factors x
  background : Background x
  tangent : History → Tangent
  Gm : ℝ
  threshold : ℝ
  barrier : Barrier
  collapse : BH.System field factors threshold barrier
  fixedWidths : BH.FixedWidthList.ListData collapse.pair
  prior : Composite.Prior
  scale : BH.Calibration.Ladder
  A : BH.Occupation collapse
  radius : Radius
  calibration : Body.Calibration radius
  marker : Body.Assignment factors calibration
  binding : BindingRanges.Binding marker
  moving : MovingProduct.Product marker
  reserve : Body.Reserve collapse.H
  late : ℝ → BH.Late.Profile barrier
  incidents : BH.Inputs collapse
  levels : BH.IdleLaw.Table collapse
  placement : BH.IdleLaw.Placement marker levels
  bindingPlacement : BindingRanges.Compatible binding placement.oldChains placement.laterVacancies
  movingOld : MovingProduct.Old placement.oldImage moving collapse.clock
  movingRelease : MovingProduct.WorkingRelease moving placement.oldImage movingOld incidents
  movingRegister : Body.RegisterMap x reserve
  movingSlots : MovingProduct.FreeSlots A incidents reserve movingRegister
  residualInsertion : ResidualSlots.Comparison incidents movingRegister
  clock : BH.IdleLaw.Chart placement
  emission : BH.IdleLaw.Link placement clock

variable (d : ScalarChoices x)
def regularReadings :=
  Composite.complete d.prior ∧
    (∀ i, BH.Calibration.pairReadings d.scale d.prior d.collapse i) ∧
    ∀ D, CompactShapes D → ∃ a : BH.Atlas D d.threshold,
      BH.RegularTestsAt d.field d.barrier d.collapse.H a d.collapse.fitModel ∧
      BH.Calibration.atlasReadings d.scale d.prior d.collapse a

def Fixed :=
  Assigned x d.factors ∧ StoppedFit x d.factors ∧
    d.Gm = c.G ∧ widths d.collapse ∧ BH.FixedWidthList.loads d.fixedWidths d.field ∧
    BH.protectedCentres d.field d.background d.threshold ∧ regularReadings d ∧
    sharpPrices x d.calibration ∧ hardPrices x d.calibration ∧
    BH.selectorLaw d.collapse.clock ∧ FactorBounds d.factors ∧ NewSupports d.factors ∧
    BH.Late.exhausts d.collapse.designs d.late ∧
    ∀ᶠ R in atTop, (d.late R).β = d.collapse.designs.pressureSteps.inner

def ContinuumClause := ScalarContinuum x ∧ installedArrays x ∧ Assigned x d.factors
def DynamicsClause :=
  EinsteinLimit d.field d.background d.tangent ∧ Radiation d.field d.background ∧
    RadialAssignment.Selected d.field d.factors
open Stations ScalarModel.Null in
def suppliedPorts :=
  ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
    ∃ P : Prior d.background χ b d.collapse.H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces d.field d.tangent P ∧
      Comm.delivery d.field d.background d.tangent P ∧
      ∃ U : Network d.field d.tangent P, Survey U ∧
        NativeNetwork.OnNetwork U
          (fun n L K σ => d.rule.operate (.write χ a b η n L K σ.read))
          (fun n L disk i => d.rule.operate (.pilot χ a b η n L disk i))
          (fun n L disk M => d.rule.operate (.receive χ a b η n L disk M))

theorem suppliedPorts.original (h : suppliedPorts d) :
    commonPorts d.collapse.H d.field d.background d.tangent := by
  intro χ hχ
  filter_upwards [h χ hχ] with a ha
  apply ha.mono
  intro b hb
  filter_upwards [hb] with η hη
  obtain ⟨P, center, faces, delivery, U, survey, _⟩ := hη
  exact ⟨P, center, faces, delivery, U, survey⟩

def ExperimentClause :=
  Experiments d.rule d.field d.background d.tangent d.Gm ∧
    Boundary d.field d.background d.tangent ∧ OneDate d.field d.background d.tangent ∧
    suppliedPorts d
def CollapseClause :=
  onceAdmitted d.collapse ∧ MassLoss d.collapse ∧ Purification d.A d.radius ∧
    WriteAccess.Grants d.rule d.A d.radius
def StatesClause :=
  Microstates d.A d.radius d.calibration d.background d.tangent d.reserve ∧
    BH.Body.Receipt d.collapse d.calibration d.rule
def DrivenClause := BH.Driven.powered d.rule d.late d.marker d.A d.moving d.incidents
def IdleClause := BH.IdleLaw.fieldOnly d.rule d.late d.emission d.A d.incidents

structure OnScalar (d : ScalarChoices x) : Prop where
  choices : Fixed d
  continuum : ContinuumClause d
  dynamics : DynamicsClause d
  experiments : ExperimentClause d
  collapse : CollapseClause d
  states : StatesClause d
  driven : DrivenClause d
  idle : IdleClause d
  incident : d.incidents.onOccupation d.A d.radius
  reachedPressure : ReachedInverse.pressureWithOccupation (a := d.incidents) d.A
  transport : Admission.compatible x
  feedback : Transport.adaptive x.H
  registered : Transport.registers x
  measured : RecordMasks.Measured x
  operated : OperatedLimits.Installed d.rule
  bare : NativeBare.OnSystem d.collapse
  radialEnds : RadialGroup.RadialEnds d.factors
  rotation : ExtraRotation.Principal d.factors
  frames : Transport.transported x
  reindex : Transport.passive x
  coordinates : Section.OnSections d.background d.tangent
  proper : ProperChange.Transport d.background
  descent : ProperChange.Descent d.background
  calibration : Transport.priorInvariant

theorem continuumIff : ContinuumClause d ↔
    FullFit x.Q.cutoff x.C x.Q.embed ∧ Assigned x d.factors :=
  Construction.fixedFactors x d.factors

/-- The supplied witness is an input to both eliminations. The closing
word and the register design vary independently after it has been fixed. -/
theorem twoDesigns (a : OnScalar d) (w : History) (hw : closing c w) (t : Body.Trial) :
    (∃ r, ReturnWave d.background w r ∧ (scalarList c w → TensorOnly r)) ∧
      BH.Body.tests d.collapse d.radius t d.background d.tangent := by
  obtain ⟨r, hr, tr, _⟩ := a.dynamics.2.1.2.2 w hw
  exact ⟨⟨r, hr, tr⟩, a.states.1.2.2.2.2.2.2 t⟩

theorem allMarks (a : OnScalar d) (i : Bool) :
    BH.BareReadings d.collapse i ∧
      BH.Body.tests d.collapse d.radius (.bare i false) d.background d.tangent ∧
      BH.Body.tests d.collapse d.radius (.bare i true) d.background d.tangent :=
  ⟨(a.collapse.2.1.both i).1, a.states.1.2.2.2.2.2.2 _, a.states.1.2.2.2.2.2.2 _⟩

theorem sameIdentification (a : OnScalar d) (z : Label) (v : x.H.E) :
    x.kick z v = d.factors.finalMap
      (x.θ.boundary.cut.W z (d.factors.finalMap.symm v)) :=
  assignedKick x d.factors a.choices.1 z v

theorem sevenIntervals (a : OnScalar d) (j : ℕ) (h : 3 ≤ j) :
    (Body.neighbours j).card = 7 ∧ BH.Body.saved d.A d.reserve :=
  ⟨Body.reserveSeven j h, a.states.1.2.2.2.2.2.1⟩

theorem oneEpoch (a : OnScalar d) (i : Bool) (u v : ℝ) :
    Nonempty (BH.Calibration.Setting d.prior d.scale d.field (d.collapse.pair.ref i).evolution u) ∧
    Nonempty (BH.Calibration.Setting d.prior d.scale d.field (d.collapse.pair.ref i).evolution v) := by
  have p : regularReadings d := a.choices.2.2.2.2.2.2.1
  exact ⟨(p.2.1 i).original.atDate u, (p.2.1 i).original.atDate v⟩

theorem Fixed.guard (a : Fixed d) :
    BH.weakMargin d.field d.background d.threshold ∧ 2 < d.threshold ∧
    BH.selectorLaw d.collapse.clock := by
  obtain ⟨_, _, _, _, _, bound, _, _, _, selector, _⟩ := a
  exact ⟨bound.weak, bound.strict, selector⟩

theorem Fixed.exhausts (a : Fixed d) : BH.Late.exhausts d.collapse.designs d.late :=
  a.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Fixed.blend (a : Fixed d) :
    ∀ᶠ R in atTop, (d.late R).β = d.collapse.designs.pressureSteps.inner :=
  a.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem Fixed.identifications (a : Fixed d) :
    let f := d.factors
    afterAssignment x f ∧ FactorBounds f ∧
    (GraphControl x.F.energy (f.stopped.trans (f.particle.symm.trans f.radial)) ∧
      GraphControl x.F.energy (f.stopped.trans (f.particle.symm.trans f.radial)).symm) ∧
    ∀ v, x.J (x.F.number.P (Set.Iic 2) v) = f.stopped (x.F.number.P (Set.Iic 2) v) := by
  obtain ⟨maps, aux, _, _, _, _, _, _, _, _, costs, small, _⟩ := a
  exact ⟨aux.comparison, costs, costs.stopped, fun v => by rw [maps.2.1, small.agree]⟩

theorem statesAtBothDates (a : OnScalar d) (i : Bool) :
    ∃ e l, BH.Body.references d.collapse d.radius (.bare i false) e ∧
      BH.Body.references d.collapse d.radius (.bare i true) l := by
  obtain ⟨_, ⟨⟨e, he⟩, _⟩, ⟨⟨l, hl⟩, _⟩⟩ := allMarks d a i
  exact ⟨e, l, he, hl⟩

theorem afterFeedback (a : OnScalar d) {K L : Hilbert} {S Y Z : Type}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (I : Instrument x.H K S Y) (J : Instrument K L (S × Y) Z) :
    ∃ F, Transport.joins I J F ∧ ∀ ρ s E, MeasurableSet E →
      (F.event s (Prod.fst ⁻¹' E)).probability ρ = (I.event s E).probability ρ := by
  obtain ⟨F,h,_⟩ := a.feedback K L S Y Z I J
  exact ⟨F,h,Transport.firstRecord h⟩

theorem reachedRectangles (a : OnScalar d) : RecordMasks.Rectangles x :=
  RecordMasks.movingMasks x ((continuumIff d).mp a.continuum).1 a.measured

theorem actualMasks (a : OnScalar d) (bg bs : ℕ) :
    Transport.allMasks (x.Q.cutoff.array bg bs actualLevel) x.C
      (fun i => x.Q.embed (site i)) :=
  (a.registered bg bs actualLevel (List.mem_cons_self ..)).1

theorem afterDegree (a : OnScalar d) (bg bs : ℕ) :
    Transport.onFlags (x.Q.cutoff.array bg bs (fun _ => none)) x.C
      (fun i => x.Q.embed (site i)) :=
  (a.registered bg bs (fun _ => none) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2

end QG.Canonical
