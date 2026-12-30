import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySliceInstallation

/-! Assemble the terminal link from the original labelled entrance, the
preplacement feed and the signed packed action at the installed chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.OldSource
open QG.Canonical.BH.IdleLaw
  (Bodies Chart Exit Feed Link Live Placement activeKey activated)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryLink

open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryOpening (Family)
open PhysicalFrozenChart (chart exists_onto_labels feedBeforePlacement feedBeforePlacement_installed
  induced_labelsAt_of_same_sections labelsAt lift oldRead_installedOpening read_labelsAt
  whole_ageMask whole_norm_on_key)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalStationaryPackedRead (readData)
open PhysicalPolygonResidualSupport (Windows)
open private transportLabels from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenLabels

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  (calibration : IncidentCalibration.OnInputs a)
  (A : Family B)

private theorem dyadPos (s : Live B) : 0 < r s.val.1 := by unfold r; positivity

/-- The physical data fixed at one original live key, before choosing
the emission contraction. The given labelled entrance is completed only
on the orthogonal complement of the old section span. -/
structure FeedInputs (s : Live B) where
  sections : Sections x (A.table.atKey s).frame
  original : Labelled a (r s.val.1) (dyadPos s) sections
  divide : Split x.H x.H x.H
  right : ∀ U : Op x.H, original.split.right.pull U =
    (a.released.placement (r s.val.1)).residual.right.pull U
  bodies : Bodies p (A.table.atKey s)
  admission : PartnerEntry.Admission (A.table.atKey s).axes sections
  induced : ∀ R (hR : 0 < R), BH.active R s.val.1 →
    EntryFrame.Induced admission (labelsAt original calibration R hR)
  partner : PartnerBody.Data x p (A.table.atKey s).d (A.table.atKey s).partnerFrame
    bodies.τ bodies.C bodies.axis bodies.large
  exit : Exit (A.table.atKey s)

variable {calibration A}
  [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (U : ∀ s : Live B, FeedInputs (p := p) calibration A s)

private def completed (s : Live B) :=
  (exists_onto_labels (U s).original).choose

private theorem completed_spec (s : Live B) : (completed U s).split = (U s).original.split ∧
    Function.Surjective (completed U s).labels ∧
    ∀ v, (completed U s).labels ((U s).sections.pre v) = (U s).original.labels ((U s).sections.pre v) :=
  (exists_onto_labels (U s).original).choose_spec

variable [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]

/-- The feed already carries the completed frozen labels and the literal
exit before its slot actions are packed. -/
def source (s : Live B) : Feed p (A.table.atKey s) :=
  let V := U s
  feedBeforePlacement reads s A.table (completed U s) V.divide (completed_spec U s).2.1
    V.bodies V.admission V.partner V.exit

private def sections (R : ℝ) (hR : 0 < R) (s : Live B) :
    Labelled a R hR (source reads U s).sections :=
  labelsAt (completed U s) calibration R hR

private theorem sections_at_native (s : Live B) {hr : 0 < r s.val.1} :
    sections reads U (r s.val.1) hr s = completed U s := by
  unfold sections labelsAt transportLabels
  rfl

private def labelled (s : Live B) (hr : 0 < r s.val.1) :
    FrozenField.Chart (sections reads U (r s.val.1) hr s) (source reads U s).divide :=
  chart _ _ (fun u => by
    change (completed U s).split.right.pull u = _
    rw [(completed_spec U s).1]
    exact (U s).right u)

variable {Y : Body.Assignment f p} {D : Placement Y A.table} {L : Chart D}
  (angle : OpeningAngle.Data a (activeKey B) (activated B A.table) L.positive D.cosine D.sine D.sigma)
  (spectrum : D.sigma = OpeningInstallation.resolution reads)

include angle spectrum in
private theorem source_whole (s : Live B) :
    PhysicalFrozenChart.WholeRead (D := D) (K := L) s (completed U s)
      (source reads U s).divide (source reads U s).whole s.property.1.1 :=
  let V := U s
  feedBeforePlacement_installed reads s A.table (completed U s) V.divide (completed_spec U s).2.1
    V.bodies V.admission V.partner V.exit angle (congrFun spectrum s.val.1)

section WithRead

variable
  (copies : ∀ s : Live B, EmissionSpace.Copies p (A.table.atKey s).initial
    (source reads U s).bodies.τ (source reads U s).bodies.C (A.table.atKey s).d
    (A.table.atKey s).polygonShapes D.shifts.IZ)

/-- Assemble the original terminal link with one selected physical polygon
read, whose packed action is verified on exactly the same insertion. -/
def linkWithRead
    (readBundle : ∀ s : Live B, QG.Scalar.Integration.PhysicalPolygonReadData (A.table.atKey s))
    (hPacked : QG.Scalar.Integration.PhysicalPolygonPackedAction D L (source reads U) readBundle)
    (sourceLevels : ∀ k j, D.shifts.source.level k (j,true) = PhysicalAdmittedDepths.level copies k j)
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
    Link D L where
  input := a
  angle := angle
  source := source reads U
  copies := copies
  enclosure k j v := by
    rw [sourceLevels k j]
    exact PhysicalAdmittedDepths.level_fixed_iff copies k j v
  distinct _ _ _ hne _ hu _ hv :=
    PhysicalAdmittedSignedGram.cross_key_inner A hne _ _ hu hv
  cover := cover
  bodyBandScale := bodyBandScale
  bodyInterior := bodyInterior
  storedInterior := storedInterior
  sections := sections reads U
  induced R hR s active := induced_labelsAt_of_same_sections calibration
    ((U s).induced R hR active) (completed_spec U s).1 (completed_spec U s).2.2
  labelled := labelled reads U
  sameLabels s hr R hR _ v z := by
    change PhysicalFrozenChart.read (sections reads U (r s.val.1) hr s) _
      ((source reads U s).divide.pair v z) =ᵐ[_] _
    rw [sections_at_native]
    exact read_labelsAt (completed U s) (source reads U s).divide calibration R hR v z
  frozenField s _ hr v := by
    change lift (sections reads U (r s.val.1) hr s) _ _ =ᵐ[_] _
    rw [sections_at_native]
    exact source_whole reads U angle spectrum s v
  constantChart s v := ⟨whole_norm_on_key angle s _ _ _ s.property.1.1
    (source_whole reads U angle spectrum s) v,
    fun _ hI => whole_ageMask angle s _ _ _ s.property.1.1
      (source_whole reads U angle spectrum s) v hI⟩
  opening s j v := oldRead_installedOpening angle s _ _ _ s.property.1.1
    (source_whole reads U angle spectrum s) j v
  image s := (readBundle s).read
  separate := PhysicalAdmittedSignedGram.separated_foci A _
  action := QG.Scalar.Integration.physicalPolygon_linkAction D L (source reads U) readBundle hPacked

end WithRead

variable
  (windows : ∀ s : Live B, Windows s.val (source reads U s).bodies.C)
  (gram : ∀ s : Live B, SameArmGram A s (source reads U s))
  (copies : ∀ s : Live B, EmissionSpace.Copies p (A.table.atKey s).initial
    (source reads U s).bodies.τ (source reads U s).bodies.C (A.table.atKey s).d
    (A.table.atKey s).polygonShapes D.shifts.IZ)

private abbrev polygon (s : Live B) :=
  readData A s (source reads U s) (windows s) (gram s)

/-- The actual terminal link on the original input. The remaining
hypotheses concern the physical body graphs, shift enclosure, admission
separation, and the identification of the two installed factors. -/
def link
    (sourceLevels : ∀ k j, D.shifts.source.level k (j,true) = PhysicalAdmittedDepths.level copies k j)
    (hDyad : ∀ s : Live B, 8 ≤ s.val.1)
    (hSeparation : ∀ (s : Live B) m, m ≤ (A.table.atKey s).initial →
      IdleLaw.threshold s.val < IdleLaw.mass s.val m →
      LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) (source reads U s).bodies.C)
    (hAction : D.A = PhysicalAdmittedRead.signed
      (PhysicalStationarySliceInstallation.positiveRead reads A (source reads U)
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
  linkWithRead reads U angle spectrum copies (polygon reads U windows gram)
    (PhysicalStationarySliceInstallation.packedAction reads A (source reads U) windows gram copies
      hDyad hSeparation angle spectrum hAction)
    sourceLevels cover bodyBandScale bodyInterior storedInterior

end QG.Scalar.Microscopic.PhysicalStationaryLink
