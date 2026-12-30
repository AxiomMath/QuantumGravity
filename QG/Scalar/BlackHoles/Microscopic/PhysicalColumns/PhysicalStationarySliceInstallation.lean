import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPackedRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryAdmission
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledSlicePlacement
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedLinkAction

/-! The installed packed read places the original whole released slice in
the zeroth admitted space with its actual place equation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BindingRanges
open QG.Canonical.BH.IdleLaw (Feed Live Placement Chart activeKey activated)

namespace QG.Scalar.Microscopic.PhysicalStationarySliceInstallation

open PhysicalStationaryOpening (Family)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalStationaryPackedRead (readData readData_profiles readData_coefficient_mem_range)
open PhysicalPolygonResidualSupport (Windows)
open OpeningInactiveStore (ReleasedRead)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (A : Family B) (G : ∀ key : Live B, Feed p (A.table.atKey key))
  (windows : ∀ key : Live B, Windows key.val (G key).bodies.C)
  (gram : ∀ key : Live B, SameArmGram A key (G key))
  {IZ : Iso x.H x.H}
  (copies : ∀ key : Live B, QG.Canonical.EmissionSpace.Copies p (A.table.atKey key).initial
    (G key).bodies.τ (G key).bodies.C (A.table.atKey key).d (A.table.atKey key).polygonShapes IZ)

private abbrev installedReads (key : Live B) :=
  readData A key (G key) (windows key) (gram key)

/-- A uniform all-slot admission test gives the original released
placement using the actual coefficient insertion on every live key. -/
def slicePlacements (hDyad : ∀ key : Live B, 8 ≤ key.val.1)
    (hSeparation : ∀ (key : Live B) m, m ≤ (A.table.atKey key).initial →
      IdleLaw.threshold key.val < IdleLaw.mass key.val m →
      LargeBodyReads.Separation key.val (IdleLaw.mass key.val m) (G key).bodies.C) :
    PhysicalPreplacementAction.SlicePlacements reads copies
      (fun key => (installedReads A G windows gram key).read) :=
  PhysicalInstalledSlicePlacement.slicePlacements reads A G
    (installedReads A G windows gram)
    (fun key u _ z => readData_coefficient_mem_range A key (G key) (windows key) (gram key) z u)
    copies windows (fun key => readData_profiles A key (G key) (windows key) (gram key))
    (fun key u _ z => PhysicalStationaryAdmission.literalColumn_mem_span A key (G key) (copies key)
      u z (windows key) (hDyad key) (hSeparation key))

variable (hDyad : ∀ key : Live B, 8 ≤ key.val.1)
  (hSeparation : ∀ (key : Live B) m, m ≤ (A.table.atKey key).initial →
    IdleLaw.threshold key.val < IdleLaw.mass key.val m →
    LargeBodyReads.Separation key.val (IdleLaw.mass key.val m) (G key).bodies.C)

/-- The original released slice supplies the positive strong read on
every dyad. The chart construction itself separates all live foci. -/
def positiveRead : PhysicalAdmittedRead.PositiveRead copies :=
  PhysicalPreplacementAction.positiveRead
    (slicePlacements reads A G windows gram copies hDyad hSeparation)
    (PhysicalAdmittedSignedGram.separated_foci A _)

/-- The signed extension of the actual physical read is contractive on
the whole late range, with the reflected pairing paid by its geometry. -/
theorem signed_norm_le (j : ℕ) (v : x.H.E) :
    ‖PhysicalAdmittedRead.signed (positiveRead reads A G windows gram copies hDyad hSeparation) j v‖ ≤
      ‖lateProjection B.clock j v‖ :=
  PhysicalAdmittedRead.signed_norm_le _
    (PhysicalAdmittedSignedGram.outputApart_of_slicePlacements A G _ copies
      (slicePlacements reads A G windows gram copies hDyad hSeparation)) j v

/-- The same signed slot sum is the admitted part of the actual
second-column completion. Its support and contraction come from the
original key slices and their reflected pairing. -/
def admittedRead
    {S : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs S}
    {apart : PhysicalAdmittedDepths.Apart copies} {transport : PhysicalAdmittedDepths.Transport copies}
    (source : E.source = PhysicalAdmittedDepths.mixedLevels copies S apart transport) :
    PhysicalSecondColumns.AdmittedRead (lateProjection B.clock)
      (PhysicalAdmittedDepths.admittedEnclosure copies S apart transport source) :=
  PhysicalAdmittedRead.admittedRead (positiveRead reads A G windows gram copies hDyad hSeparation) source
    (PhysicalAdmittedSignedGram.outputApart_of_slicePlacements A G _ copies
      (slicePlacements reads A G windows gram copies hDyad hSeparation))

/-- Build the clock's actual second columns on the same admitted
read and the original 8r and 16r banks. -/
def columns
    {S : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs S}
    {apart : PhysicalAdmittedDepths.Apart copies} {transport : PhysicalAdmittedDepths.Transport copies}
    (source : E.source = PhysicalAdmittedDepths.mixedLevels copies S apart transport)
    {Y : Body.Assignment f p} (old : LateRanges.OldImage Y (lateProjection B.clock))
    (binding : Binding Y) (moving : Moving old)
    {D₀ second : ℕ → Op x.H} {L : LaterVacancies f D₀ second}
    (compatible : Compatible binding moving L)
    (patch : ∀ out i, L.patch out i = EmissionBanks.patch x (out, i))
    (rows : OpeningOccupiedRestrictions.RowVacancySeparation x p Y.first)
    (support : OpeningOccupiedRestrictions.BindingSupport B.clock Y)
    (ranges : ∀ j, (S.source (false, j)).space = (lateProjection B.clock j).range)
    (head : ∀ j, (RadialEmissionBank.physicalLevels S true).level 0 j * E.head =
      E.head * PhysicalSecondColumns.dyad E j) :
    PhysicalClockFactor.ColumnInputs E f :=
  PhysicalSecondColumns.columnInputs old binding moving compatible patch rows support _
    (admittedRead reads A G windows gram copies hDyad hSeparation source) ranges head

/-- At a placement built from this very signed read and released spectrum, the packed
action is the actual slot sum for all positive inputs, with the canonical incident passed
to every original feed. -/
theorem packedAction {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}
    (angles : QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B A.table)
      L.positive D.cosine D.sine D.sigma)
    (hSpectrum : D.sigma = OpeningInstallation.resolution reads)
    (hAction : D.A = PhysicalAdmittedRead.signed
      (positiveRead reads A G windows gram copies hDyad hSeparation)) :
    QG.Scalar.Integration.PhysicalPolygonPackedAction D L G (installedReads A G windows gram) :=
  PhysicalPackedLinkAction.of_actionLaw G (installedReads A G windows gram)
    (PhysicalPreplacementAction.actionLaw_of_signed
      (slicePlacements reads A G windows gram copies hDyad hSeparation)
      (PhysicalAdmittedSignedGram.separated_foci A _) angles hSpectrum hAction)

end QG.Scalar.Microscopic.PhysicalStationarySliceInstallation
