import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryEnergyInstallation
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockNativeChart

/-! Install the terminal link on the chart built from its own signed
stationary columns and the original native resolution. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BindingRanges
open QG.Canonical.BH.IdleLaw (Chart Feed Link Live Placement activeKey activated)
open QG.Scalar.Binding

namespace QG.Scalar.Microscopic.PhysicalNativeEnergyLink

open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryOpening (Family)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open RadialEmissionBank (PhysicalSources FactorInputs)
open ReleasedClockResolution (nativeOpeningReads)
open OpeningInstallation (nativeChart nativeChart_openingAngle)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 2048

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}

/-- Admission on one feed, with the copies using its installed physical
shift and the residual tests on its original incoming sections. -/
structure Admission (A : Family B) (G : ∀ s : Live B, Feed p (A.table.atKey s))
    (IZ : Iso x.H x.H) where
  windows : ∀ s : Live B, Windows s.val (G s).bodies.C
  gram : ∀ s : Live B, SameArmGram A s (G s)
  copies : ∀ s : Live B, EmissionSpace.Copies p (A.table.atKey s).initial
    (G s).bodies.τ (G s).bodies.C (A.table.atKey s).d (A.table.atKey s).polygonShapes IZ
  dyad : ∀ s : Live B, 8 ≤ s.val.1
  separation : ∀ (s : Live B) m, m ≤ (A.table.atKey s).initial →
    IdleLaw.threshold s.val < IdleLaw.mass s.val m →
      LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) (G s).bodies.C

/-- Sum the original admitted reads at each key and add the mate on the
negative original band. -/
def Admission.signedRead {A : Family B} {G : ∀ s : Live B, Feed p (A.table.atKey s)}
    {IZ : Iso x.H x.H} (R : Admission A G IZ)
    (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj) : ℕ → Op x.H :=
  PhysicalAdmittedRead.signed (PhysicalStationaryEnergyInstallation.positiveRead reads A G
    R.windows R.gram R.copies R.dyad R.separation)

variable {Y : Body.Assignment f p} {μ : Measure Front.Fine}
  {S : PhysicalSources x} {E : FactorInputs S}
  [SFinite (a.released.placement (r 0)).labelMeasure]
  (incidents : IncidentCalibration.OnInputs a) (A : Family B)
  (U : ∀ s : Live B, FeedInputs (p := p) incidents A s)

private def installedReads :
    ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj :=
  nativeOpeningReads (a := a) incidents

variable (C : PhysicalClockFactor.ColumnInputs E f) (fullLate : PhysicalClockResolution.FullLate B C)

private def installedInputs : PhysicalClockFactor.Inputs E f :=
  OpeningInstallation.inputs (a := a) (installedReads incidents) C A.table fullLate

variable (reserve : Body.Reserve B.H)
  (anchor : Measure.AbsolutelyContinuous
    (a.released.placement (r 0)).labelMeasure (NativeWindow.anchor a μ))
  (placement : PhysicalClockFactor.PlacementInputs (installedInputs incidents A C fullLate) Y A.table)
  (actions : PhysicalClockFactor.Actions (installedInputs incidents A C fullLate))

private def installedPlacement : Placement Y A.table :=
  PhysicalClockFactor.placement (installedInputs incidents A C fullLate) placement

private def installedChart : Chart (installedPlacement incidents A C fullLate placement) :=
  nativeChart (a := a) (Y := Y) incidents C A.table fullLate reserve anchor placement actions

theorem placement_shift :
    (PhysicalClockFactor.placement
      (OpeningInstallation.inputs (nativeOpeningReads incidents) C A.table fullLate)
      placement).shifts.IZ = E.source.shift := rfl

variable
  [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]

private def installedFeed : ∀ s : Live B, Feed p (A.table.atKey s) :=
  source (a := a) (p := p) (installedReads incidents) U

variable (R : Admission A (installedFeed incidents A U) E.source.shift)

/-- The terminal link uses the same signed slot sum in the column
construction, the native chart and the canonical summed emission action. -/
def link
    (sourceLevels : ∀ k j, E.source.level k (j, true) = PhysicalAdmittedDepths.level R.copies k j)
    (admitted : PhysicalClockFactor.admitted (installedInputs incidents A C fullLate) =
      R.signedRead (installedReads incidents))
    (cover : ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      let P := A.table.atKey s
      TravelHeight.Covers P.d P.initial P.join.χ (installedFeed incidents A U s).bodies.C)
    (bodyBandScale : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      (installedFeed incidents A U s).bodies.C ≤ r j ^ ε)
    (bodyInterior : ∀ σ > (0 : ℝ), ∀ q > (0 : ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m, σ * r j ≤ IdleLaw.mass s.val m →
        IdleLaw.threshold s.val < IdleLaw.mass s.val m → IdleLaw.mass s.val m ≤ 2 * s.val.2.1 →
        BodyPlacement.InteriorGraph x ((installedFeed incidents A U s).bodies.axis m)
          (dagger b.b * IdleLaw.mass s.val m) (r j ^ (1/4 : ℝ)) (r j ^ (-q)) l)
    (storedInterior : ∀ σ > (0 : ℝ), ∀ q > (0 : ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m, σ * r j ≤ IdleLaw.mass s.val m →
        IdleLaw.threshold s.val < IdleLaw.mass s.val m → IdleLaw.mass s.val m ≤ 2 * s.val.2.1 →
        (installedFeed incidents A U s).partner.interior m
          (dagger b.b * IdleLaw.mass s.val m) (r j ^ (1/4 : ℝ)) (r j ^ (-q)) l) :
    Link (PhysicalClockFactor.placement
      (OpeningInstallation.inputs (nativeOpeningReads incidents) C A.table fullLate) placement)
      (nativeChart incidents C A.table fullLate reserve anchor placement actions) := by
  let D : Placement Y A.table := installedPlacement incidents A C fullLate placement
  let L : Chart D := installedChart incidents A C fullLate reserve anchor placement actions
  have angles : OpeningAngle.Data a (activeKey B) (activated B A.table)
      L.positive D.cosine D.sine D.sigma :=
    nativeChart_openingAngle (a := a) (Y := Y) incidents C A.table fullLate reserve anchor placement actions
  exact PhysicalStationaryEnergyInstallation.link
    (a := a) (p := p) (calibration := incidents) (A := A) (D := D) (L := L)
    (installedReads incidents) U angles rfl R.windows R.gram R.copies sourceLevels R.dyad R.separation admitted
    cover bodyBandScale bodyInterior storedInterior

end QG.Scalar.Microscopic.PhysicalNativeEnergyLink
