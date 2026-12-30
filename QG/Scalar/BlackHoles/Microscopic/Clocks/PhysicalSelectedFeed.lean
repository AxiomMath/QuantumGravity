import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalInstalledFillingBodies

/-! Mount the chosen body and stored partner on the original labelled
old feed without replacing its incident inputs or label measure. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Bodies Exit Feed Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedFeed

open QG.Canonical.BH.OldSource (Sections Labelled)
open PhysicalFrozenChart (labelsAt)
open PhysicalStationaryOpening (Family)
open PhysicalInstalledStoredInterior (Stage)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open OpeningInactiveStore (ReleasedRead)
open private dyadPos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {calibration : IncidentCalibration.OnInputs a} {A : Family B}

/-- The old labelled columns, split and entrance action can be fixed
before choosing the filling and its two physical output factors. -/
structure Front (calibration : IncidentCalibration.OnInputs a) (A : Family B) (key : Live B) where
  sections : Sections x (A.table.atKey key).frame
  original : Labelled a (r key.val.1) (dyadPos key) sections
  divide : Split x.H x.H x.H
  right : ∀ U : Op x.H, original.split.right.pull U =
    (a.released.placement (r key.val.1)).residual.right.pull U
  admission : PartnerEntry.Admission (A.table.atKey key).axes sections
  induced : ∀ R (hR : 0 < R), BH.active R key.val.1 →
    EntryFrame.Induced admission (labelsAt original calibration R hR)

variable {τ C rate count ext : ℝ} {bd : ℕ → ℝ} {hard : ℝ → x.H.E} {key : Live B}

/-- The body and stored partner installed at a single opening. -/
structure BodyInputs (p : Body.Calibration b) (A : Family B) (key : Live B) where
  bodies : Bodies p (A.table.atKey key)
  partner : PartnerBody.Data x p (A.table.atKey key).d (A.table.atKey key).partnerFrame
    bodies.τ bodies.C bodies.axis bodies.large

/-- Both the early defaults and selected openings retain the exact old
front on which their respective body and dated exit are installed. -/
def mount (H : Front calibration A key) (V : BodyInputs p A key)
    (E : Exit (A.table.atKey key)) : PhysicalStationaryLink.FeedInputs (p := p) calibration A key where
  sections := H.sections
  original := H.original
  divide := H.divide
  right := H.right
  bodies := V.bodies
  admission := H.admission
  induced := H.induced
  partner := V.partner
  exit := E

/-- Mount the selected body and its own installed partner. -/
def inputs (H : Front calibration A key)
    (V : Stage p (A.table.atKey key) τ C rate count ext bd hard)
    (E : Exit (A.table.atKey key)) : PhysicalStationaryLink.FeedInputs (p := p) calibration A key :=
  mount H ⟨V.bodies, V.assembly.install⟩ E

variable [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (U : ∀ k : Live B, PhysicalStationaryLink.FeedInputs (p := p) calibration A k)

/-- The native frozen source keeps the inserted body and partner axes
at each slot. This is the matching input to the cofinal interior proof. -/
theorem source_axes (H : Front calibration A key)
    (V : Stage p (A.table.atKey key) τ C rate count ext bd hard)
    (E : Exit (A.table.atKey key)) (h : U key = inputs H V E) :
    (PhysicalStationaryLink.source reads U key).bodies = V.bodies ∧
      ∀ m, (PhysicalStationaryLink.source reads U key).partner.axis m = V.assembly.install.axis m := by
  change (U key).bodies = V.bodies ∧ ∀ m, (U key).partner.axis m = V.assembly.install.axis m
  rw [h]
  exact ⟨rfl, fun _ => rfl⟩

/-- The same-arm Gram for an installed body applies to the native source,
with the same windows on the original recoil and frame measure. -/
theorem source_sameArmGram {Cf : ℝ}
    (M : PhysicalStationaryLevelFilling.MeshFilling p (A.table.atKey key) τ Cf rate count ext bd)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Set.Ioc 0 (1 / 2048))
    (I : PhysicalInstalledFillingBodies.Installed M hf hr hard)
    (H : Front calibration A key) (E : Exit (A.table.atKey key))
    (h : U key = inputs H I.stage E)
    (geometry : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hWindows : Windows key.val (PhysicalStationaryLink.source reads U key).bodies.C)
    (hDyad : 25 ≤ key.val.1) :
    SameArmGram A key (PhysicalStationaryLink.source reads U key) :=
  PhysicalInstalledFillingBodies.installed_sameArmGram A key _ M hf hr I geometry
    (source_axes reads U H I.stage E h).1 hWindows hDyad

end QG.Scalar.Microscopic.PhysicalSelectedFeed
