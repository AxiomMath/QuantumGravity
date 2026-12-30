import QG.Canonical.Joint
import QG.Scalar.Fields.Operators.Registered
import QG.Scalar.Integration.Registered
import QG.Scalar.BlackHoles.Binding.Vacancies.Radius
import QG.Scalar.BlackHoles.Binding.Vacancies.Reserve

/-! The physical choices at the calibrated radius and one common reserve. -/

noncomputable section

namespace QG.Scalar.Integration
open ScalarModel Canonical ScalarModel.BH ScalarModel.Null Boson Witness QG.Approximation

/-- Collapse data at the selected field and factors. The reserve will use
the supplied positive upper bounds on the native taper widths. -/
structure CollapseChoices {c : Constants} {x : Realized c} (w : Field x)
    (f : Factors x) where
  threshold : ℝ
  barrier : Barrier
  collapse : Canonical.BH.System w f threshold barrier
  widths : BH.FixedWidthList.ListData collapse.pair
  A : BH.Occupation collapse
  late : ℝ → BH.Late.Profile barrier
  incidents : BH.Inputs collapse
  caps : ℕ → ℝ
  caps_pos : ∀ k, 0 < caps k

namespace CollapseChoices
variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} (C : CollapseChoices w f)

def reserve : Body.Reserve C.collapse.H :=
  QG.Scalar.Binding.reserveBelow C.collapse.H C.caps C.caps_pos

theorem reserve_below (k : ℕ) : C.reserve.δ k < C.caps k :=
  QG.Scalar.Binding.reserveBelow_width_lt _ _ _ k

end CollapseChoices

/-- The same marker, modes, reserve and incidents index all later choices.
In particular the moving release, residual slots and idle clock are
formed on the already fixed occupation and placement. -/
structure InstalledChoices {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    (C : CollapseChoices w f) where
  rule : Admission.Rule x
  prior : Composite.Prior
  scale : BH.Calibration.Ladder
  marker : Body.Assignment f QG.Scalar.Binding.radiusCalibration
  binding : BindingRanges.Binding marker
  moving : MovingProduct.Product marker
  levels : BH.IdleLaw.Table C.collapse
  placement : BH.IdleLaw.Placement marker levels
  bindingPlacement : BindingRanges.Compatible binding placement.oldChains placement.laterVacancies
  movingOld : MovingProduct.Old placement.oldImage moving C.collapse.clock
  movingRelease : MovingProduct.WorkingRelease moving placement.oldImage movingOld C.incidents
  movingRegister : Body.RegisterMap x C.reserve
  movingSlots : MovingProduct.FreeSlots C.A C.incidents C.reserve movingRegister
  residualInsertion : ResidualSlots.Comparison C.incidents movingRegister
  clock : BH.IdleLaw.Chart placement
  emission : BH.IdleLaw.Link placement clock

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {C : CollapseChoices w f}

def calibratedChoices (e : Canonical.Background x) (S : History → Tangent)
    (P : InstalledChoices C) : ScalarChoices x where
  rule := P.rule
  field := w
  factors := f
  background := e
  tangent := S
  Gm := c.G
  threshold := C.threshold
  barrier := C.barrier
  collapse := C.collapse
  fixedWidths := C.widths
  prior := P.prior
  scale := P.scale
  A := C.A
  radius := QG.Scalar.Binding.radius
  calibration := QG.Scalar.Binding.radiusCalibration
  marker := P.marker
  binding := P.binding
  moving := P.moving
  reserve := C.reserve
  late := C.late
  incidents := C.incidents
  levels := P.levels
  placement := P.placement
  bindingPlacement := P.bindingPlacement
  movingOld := P.movingOld
  movingRelease := P.movingRelease
  movingRegister := P.movingRegister
  movingSlots := P.movingSlots
  residualInsertion := P.residualInsertion
  clock := P.clock
  emission := P.emission

/-- Specialize the collapse inputs to the installed field on the final Borel registration
and the very same eight selected factors. -/
abbrev RegisteredCollapseChoices {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) :=
  CollapseChoices (Fields.field F.finalLaws p o) (registeredFactors F p o)

/-- The checked radius supplies the shell fraction in the idle setting.
The link, actual occupation, pressure tests and execution keep their
original types and their shared incident and late-profile data. -/
theorem calibratedIdle {e : Canonical.Background x} {S : History → Tangent}
    (P : InstalledChoices C)
    (hInput : P.emission.input = C.incidents)
    (hLabels : Canonical.BH.IdleLaw.calibratedLabels C.incidents)
    (hPressure : Canonical.BH.IdleLaw.pressure C.collapse C.incidents)
    (hExchange : ScalarModel.BH.IdleLaw.exchange C.collapse.H C.barrier)
    (hHear : Canonical.BH.IdleLaw.Hear C.A)
    (hBoth : Canonical.BH.IdleLaw.bothPressures C.collapse)
    (hParts : Canonical.BH.IdleLaw.compareParts C.collapse)
    (hExecute : Canonical.BH.IdleLaw.execute P.rule C.late P.emission C.A) :
    IdleClause (calibratedChoices e S P) :=
  ⟨hInput, hLabels, hPressure, hExchange, QG.Scalar.Binding.radius_contacts.2.2,
    hHear, hBoth, hParts, hExecute⟩

end QG.Scalar.Integration
