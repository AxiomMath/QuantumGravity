import QG.Scalar.BlackHoles.Evaporation.Observations.StationaryEnergyRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryAdmission
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledSlicePlacement
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedLinkAction

/-! Use the energy-stable packed read for the original whole released slice, the signed
second columns and the canonical terminal link. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BindingRanges
open QG.Canonical.BH.IdleLaw (Feed Link Live Placement Chart activeKey activated)

namespace QG.Scalar.Microscopic.PhysicalStationaryEnergyInstallation

open PhysicalStationaryOpening (Family)
open PhysicalStationaryPackedInsertion (SameArmGram)
open QG.Scalar.Evaporation.StationaryEnergyRead
  (energyReadData energyReadData_profiles energyReadData_coefficient_mem_range)
open PhysicalPolygonResidualSupport (Windows)
open OpeningInactiveStore (ReleasedRead)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}

section Placement

variable
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (A : Family B) (G : ∀ key : Live B, Feed p (A.table.atKey key))
  (windows : ∀ key : Live B, Windows key.val (G key).bodies.C)
  (gram : ∀ key : Live B, SameArmGram A key (G key))
  {IZ : Iso x.H x.H}
  (copies : ∀ key : Live B, QG.Canonical.EmissionSpace.Copies p (A.table.atKey key).initial
    (G key).bodies.τ (G key).bodies.C (A.table.atKey key).d (A.table.atKey key).polygonShapes IZ)

abbrev energyReads (key : Live B) :=
  energyReadData A key (G key) (windows key) (gram key)

/-- A uniform all-slot admission test gives the original released
placement using the actual coefficient insertion on every live key. -/
def slicePlacements (hDyad : ∀ key : Live B, 8 ≤ key.val.1)
    (hSeparation : ∀ (key : Live B) m, m ≤ (A.table.atKey key).initial →
      IdleLaw.threshold key.val < IdleLaw.mass key.val m →
      LargeBodyReads.Separation key.val (IdleLaw.mass key.val m) (G key).bodies.C) :
    PhysicalPreplacementAction.SlicePlacements reads copies
      (fun key => (energyReads A G windows gram key).read) :=
  PhysicalInstalledSlicePlacement.slicePlacements reads A G
    (energyReads A G windows gram)
    (fun key u _ z => energyReadData_coefficient_mem_range A key (G key) (windows key) (gram key) z u)
    copies windows (fun key => energyReadData_profiles A key (G key) (windows key) (gram key))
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

private theorem slice_put_eq_original (key : Live B) (v : x.H.E) :
    (slicePlacements reads A G windows gram copies hDyad hSeparation).put key v =
      (PhysicalStationarySliceInstallation.slicePlacements reads A G windows gram copies hDyad hSeparation).put key v := by
  let input := PhysicalFrozenChart.frozenInputProjection reads key v
  let original := fun s => PhysicalStationaryPackedRead.readData A s (G s) (windows s) (gram s)
  have hEnergy := PhysicalInstalledSlicePlacement.projectedPlacement_places reads A G
    (energyReads A G windows gram)
    (fun s u _ z => energyReadData_coefficient_mem_range A s (G s) (windows s) (gram s) z u) key v
  have hOriginal := PhysicalInstalledSlicePlacement.projectedPlacement_places reads A G original
    (fun s u _ z => PhysicalStationaryPackedRead.readData_coefficient_mem_range A s (G s)
      (windows s) (gram s) z u) key v
  have h₁ := PhysicalOrderedSlotRealization.literalColumns_sum_of_places A key (G key) input
    (windows key) (energyReads A G windows gram key)
    (energyReadData_profiles A key (G key) (windows key) (gram key)) hEnergy
  have h₂ := PhysicalOrderedSlotRealization.literalColumns_sum_of_places A key (G key) input
    (windows key) (original key)
    (PhysicalStationaryPackedRead.readData_profiles A key (G key) (windows key) (gram key)) hOriginal
  exact h₁.unique h₂

private theorem positive_operator_eq_original (j : ℕ) (v : x.H.E) :
    (positiveRead reads A G windows gram copies hDyad hSeparation).operator j v =
      (PhysicalStationarySliceInstallation.positiveRead reads A G windows gram copies hDyad hSeparation).operator j v := by
  change (∑' s, PhysicalPreplacementAction.output
    (slicePlacements reads A G windows gram copies hDyad hSeparation) j s v) =
    ∑' s, PhysicalPreplacementAction.output
      (PhysicalStationarySliceInstallation.slicePlacements reads A G windows gram copies hDyad hSeparation) j s v
  refine tsum_congr fun key => ?_
  exact slice_put_eq_original reads A G windows gram copies hDyad hSeparation key
    (PhysicalPreplacementAction.keyProjection reads j key v)

/-- Enlarging the coefficient range preserves the complete original
admitted operator, with both clock signs. A placement already identified
with the original operator can use the energy-stable link at once. -/
theorem signed_eq_original :
    PhysicalAdmittedRead.signed (positiveRead reads A G windows gram copies hDyad hSeparation) =
      PhysicalAdmittedRead.signed
        (PhysicalStationarySliceInstallation.positiveRead reads A G windows gram copies hDyad hSeparation) := by
  funext j
  apply ContinuousLinearMap.ext
  intro v
  rw [PhysicalAdmittedRead.signed_apply, PhysicalAdmittedRead.signed_apply]
  have h := positive_operator_eq_original reads A G windows gram copies hDyad hSeparation j
  exact congrArg₂ (· + ·) (h _) (congrArg (QG.ScalarModel.BH.IdleLaw.mate x) (h _))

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

/-- The energy-stable installation uses the existing admitted enclosure
and gives exactly the same full signed operator in that enclosure. -/
theorem admittedRead_eq_original
    {S : RadialEmissionBank.PhysicalSources x} {E : RadialEmissionBank.FactorInputs S}
    {apart : PhysicalAdmittedDepths.Apart copies} {transport : PhysicalAdmittedDepths.Transport copies}
    (source : E.source = PhysicalAdmittedDepths.mixedLevels copies S apart transport) :
    admittedRead reads A G windows gram copies hDyad hSeparation source =
      PhysicalStationarySliceInstallation.admittedRead reads A G windows gram copies hDyad hSeparation source := by
  have h : (admittedRead reads A G windows gram copies hDyad hSeparation source).column =
      (PhysicalStationarySliceInstallation.admittedRead reads A G windows gram copies
        hDyad hSeparation source).column :=
    signed_eq_original reads A G windows gram copies hDyad hSeparation
  generalize admittedRead reads A G windows gram copies hDyad hSeparation source = a₁ at h ⊢
  generalize PhysicalStationarySliceInstallation.admittedRead reads A G windows gram copies
    hDyad hSeparation source = a₂ at h ⊢
  cases a₁
  cases a₂
  cases h
  rfl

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

/-- The 8r and 16r second columns can also be reused from the
original placement. Both constructions use the same enclosed operator. -/
theorem columns_eq_original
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
    columns reads A G windows gram copies hDyad hSeparation source old binding moving
        compatible patch rows support ranges head =
      PhysicalStationarySliceInstallation.columns reads A G windows gram copies hDyad hSeparation
        source old binding moving compatible patch rows support ranges head := by
  unfold columns PhysicalStationarySliceInstallation.columns
  rw [admittedRead_eq_original]

/-- At a placement built from this very signed read and released spectrum, the packed
action is the actual slot sum for all positive inputs, with the canonical incident passed
to every original feed. -/
theorem packedAction {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}
    (angles : QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B A.table)
      L.positive D.cosine D.sine D.sigma)
    (hSpectrum : D.sigma = OpeningInstallation.resolution reads)
    (hAction : D.A = PhysicalAdmittedRead.signed
      (positiveRead reads A G windows gram copies hDyad hSeparation)) :
    QG.Scalar.Integration.PhysicalPolygonPackedAction D L G (energyReads A G windows gram) :=
  PhysicalPackedLinkAction.of_actionLaw G (energyReads A G windows gram)
    (PhysicalPreplacementAction.actionLaw_of_signed
      (slicePlacements reads A G windows gram copies hDyad hSeparation)
      (PhysicalAdmittedSignedGram.separated_foci A _) angles hSpectrum hAction)

end Placement

section Terminal

open PhysicalStationaryLink (FeedInputs source)

variable {calibration : IncidentCalibration.OnInputs a} {A : Family B}
  [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (U : ∀ s : Live B, FeedInputs (p := p) calibration A s)
  {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}
  (angle : OpeningAngle.Data a (activeKey B) (activated B A.table) L.positive D.cosine D.sine D.sigma)
  (spectrum : D.sigma = OpeningInstallation.resolution reads)
  (windows : ∀ s : Live B, Windows s.val (source reads U s).bodies.C)
  (gram : ∀ s : Live B, SameArmGram A s (source reads U s))
  (copies : ∀ s : Live B, EmissionSpace.Copies p (A.table.atKey s).initial
    (source reads U s).bodies.τ (source reads U s).bodies.C (A.table.atKey s).d
    (A.table.atKey s).polygonShapes D.shifts.IZ)

/-- The canonical link for the energy-stable read. The dependent admitted
copies, original source and placement are shared by its packed action. -/
def link
    (sourceLevels : ∀ k j, D.shifts.source.level k (j,true) = PhysicalAdmittedDepths.level copies k j)
    (hDyad : ∀ s : Live B, 8 ≤ s.val.1)
    (hSeparation : ∀ (s : Live B) m, m ≤ (A.table.atKey s).initial →
      IdleLaw.threshold s.val < IdleLaw.mass s.val m →
      LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) (source reads U s).bodies.C)
    (hAction : D.A = PhysicalAdmittedRead.signed
      (positiveRead reads A (source reads U)
        windows gram copies hDyad hSeparation))
    (cover : ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      let P := A.table.atKey s
      TravelHeight.Covers P.d P.initial P.join.χ (source reads U s).bodies.C)
    (bodyBandScale : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ s : Live B, s.val.1 = j →
      (source reads U s).bodies.C ≤ r j ^ ε)
    (bodyInterior : ∀ σ > (0 : ℝ), ∀ q > (0 : ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m, σ*r j ≤ IdleLaw.mass s.val m →
        IdleLaw.threshold s.val < IdleLaw.mass s.val m → IdleLaw.mass s.val m ≤ 2*s.val.2.1 →
        BodyPlacement.InteriorGraph x ((source reads U s).bodies.axis m)
          (dagger b.b * IdleLaw.mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l)
    (storedInterior : ∀ σ > (0 : ℝ), ∀ q > (0 : ℝ), ∀ l : ℕ, ∀ᶠ j in atTop,
      ∀ s : Live B, s.val.1 = j → ∀ m, σ*r j ≤ IdleLaw.mass s.val m →
        IdleLaw.threshold s.val < IdleLaw.mass s.val m → IdleLaw.mass s.val m ≤ 2*s.val.2.1 →
        (source reads U s).partner.interior m
          (dagger b.b * IdleLaw.mass s.val m) (r j^(1/4:ℝ)) (r j^(-q)) l) :
    Link D L :=
  PhysicalStationaryLink.linkWithRead reads U angle spectrum copies (energyReads A (source reads U) windows gram)
    (packedAction reads A (source reads U) windows gram copies
      hDyad hSeparation angle spectrum hAction)
    sourceLevels cover bodyBandScale bodyInterior storedInterior

end Terminal

end QG.Scalar.Microscopic.PhysicalStationaryEnergyInstallation
