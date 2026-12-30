import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockNativeAnchor
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningCoefficientActions

/-! Install the opening chart on the original released measure.
The unused store retains the inactive label at each dyad. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Table Chart activeKey activated)
open QG.Scalar.Binding

namespace QG.Scalar.Microscopic.OpeningInstallation

open OpeningInactiveStore (NativePhysicalActions)
open ReleasedClockResolution (nativeOpeningReads nativeOpeningReads_diagonal)
open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalClockResolution (FullLate)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {μ : Measure Front.Fine}
  {S : PhysicalSources x} {E : FactorInputs S}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  [SFinite (a.released.placement (r 0)).labelMeasure]
  (incidents : IncidentCalibration.OnInputs a) (C : PhysicalClockFactor.ColumnInputs E f)
  (T : Table B) (full : FullLate B C)

local notation "reads" => nativeOpeningReads incidents
local notation "K" => inputs reads C T full

/-- The direct native actions supply both controls on the same chart.
Momentum on the reflected leg uses the reflected momentum cut. -/
theorem nativeActions
    (put : ∀ j (hj : B.clock.s.floor ≤ j), OpeningPhysicalReduction.PutActions B hj)
    (acts : ∀ j (hj : B.clock.s.floor ≤ j), NativePhysicalActions a hj)
    (second : ∀ j, EmissionCovariance.Data (x := x) ((C.defect j).second))
    (occupied : ∀ U : Set Space3, MeasurableSet U →
      Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))) :
    PhysicalClockFactor.Actions K := by
  apply actions reads C T full put _ _ second occupied
  · intro j hj
    let : SFinite (a.released.placement (r j)).labelMeasure :=
      (incidents.commonMeasure (r j) 0).symm ▸ inferInstanceAs
        (SFinite (a.released.placement (r 0)).labelMeasure)
    exact (acts j hj).releasedAngular (put j hj) (activated_cosine_borel T)
  · intro j hj
    let : SFinite (a.released.placement (r j)).labelMeasure :=
      (incidents.commonMeasure (r j) 0).symm ▸ inferInstanceAs
        (SFinite (a.released.placement (r 0)).labelMeasure)
    exact (acts j hj).releasedAngular (put j hj) (activated_sine_borel T)

/-- The measured diagonal is supplied by the original coefficient law
on the common native anchor. The rotation still uses the same physical
columns and placement data. -/
def nativeChart (D : Body.Reserve B.H)
    (anchor : (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a μ)
    (placement : PhysicalClockFactor.PlacementInputs K Y T)
    (actions : PhysicalClockFactor.Actions K) :
    Chart (PhysicalClockFactor.placement K placement) :=
  chart reads C T full placement actions
    (fun j hj v _ hU => nativeOpeningReads_diagonal incidents D anchor j hj 0 v hU)

/-- The chart built from this anchor exposes the original input and angle
at the identical physical placement. -/
theorem nativeChart_openingAngle (D : Body.Reserve B.H)
    (anchor : (a.released.placement (r 0)).labelMeasure ≪ NativeWindow.anchor a μ)
    (placement : PhysicalClockFactor.PlacementInputs K Y T)
    (actions : PhysicalClockFactor.Actions K) :
    let H := PhysicalClockFactor.placement K placement
    let L := nativeChart incidents C T full D anchor placement actions
    OpeningAngle.Data a (activeKey B) (activated B T) L.positive H.cosine H.sine H.sigma :=
  chartOpeningAngle reads C T full placement actions
    (fun j hj v _ hU => nativeOpeningReads_diagonal incidents D anchor j hj 0 v hU)

end QG.Scalar.Microscopic.OpeningInstallation
