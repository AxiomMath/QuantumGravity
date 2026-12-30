import QG.Scalar.BlackHoles.Microscopic.Clocks.MountedDefaultAdmission
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedNativeMeasure
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalReserveOpeningMeasure
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityFeed

/-! Assemble the early and cofinal parity mounting on the original finite
ordered sections and on the common native release measure. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)

namespace QG.Scalar.Microscopic.PhysicalParityMounting

open PhysicalStationaryOpening (FixedStageEarlyContacts StageDesign)
open PhysicalSelectedNativeFront (OrderedSections SectionRead RowCovariance)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedParitySource (Selection)
open PhysicalSelectedSource (Mounting)
open QG.Scalar.Binding NativeAmbient
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → StageDesign → ℕ → Prop}
  {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
  (Z : Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  {D : StageDesign} (P : FixedStageEarlyContacts Z.selected.signed 0 D)
  {n : ℕ} (charts : PhysicalShapeDyads.Family B n) (copy : Fin n)
  (hf : charts.floor ≤ B.clock.s.floor) (incidents : IncidentCalibration.OnInputs a)

local notation "T" => Z.selected.signed.family P.defaults charts copy hf

/-- The native label identity at the anchor also supplies each radius's
measure instance used by the original measured feed. -/
theorem labels_sFinite (incidents : IncidentCalibration.OnInputs a)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SFinite (σ j d z))
    (same : (a.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure a.read σ hσ) (R : ℝ) :
    SFinite (a.released.placement R).labelMeasure := by
  let : IsFiniteMeasure (a.released.placement R).labelMeasure :=
    (PhysicalReserveOpeningMeasure.anchor_finite σ hσ incidents same).2 R
  infer_instance

/-- The same anchor used for the mounted front also supports the full
original and added late coefficient range, with no separate key premise. -/
theorem nativeSupport (incidents : IncidentCalibration.OnInputs a)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SFinite (σ j d z))
    (same : (a.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure a.read σ hσ) :
    ((a.released.placement (r 0)).labelMeasure ≪
      NativeWindow.anchor a (ambient B σ hσ)) ∧
    ∀ j (hj : B.clock.s.floor ≤ j), ReleasedClockResolution.NativeKeySupport a hj := by
  have hAnchor := (PhysicalReserveOpeningMeasure.anchor_finite σ hσ incidents same).1
  exact ⟨hAnchor, fun _ _ => ReleasedClockResolution.nativeKeySupport_of_anchor incidents hAnchor⟩

/-- The original ordered sections and their measured rows give a
mounting and an early admission certificate on the same table. The
native input and its anchor supply every label measure in the construction. -/
theorem exists_mounting_of_nativeRows
    (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (readyBody : ∀ j ≥ B.clock.s.floor, (W 0).Ready D j)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SFinite (σ j d z))
    (labelMeasure_eq : (a.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure a.read σ hσ)
    (sections : ∀ key : Live B, OrderedSections ((T).table.atKey key))
    (rows : ∀ key : Live B, SectionRead a T key)
    (covariance : ∀ (key : Live B) R (hR : 0 < R), BH.active R key.val.1 →
      RowCovariance a (sections key) (rows key) R hR) :
    let : SFinite (a.released.placement (r 0)).labelMeasure :=
      labels_sFinite incidents σ hσ labelMeasure_eq (r 0)
    let : ∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure :=
      fun key => labels_sFinite incidents σ hσ labelMeasure_eq (r key.val.1)
    let : ∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure :=
      fun key => PhysicalReserveOpeningMeasure.separable (a.released.placement (r key.val.1)).labelMeasure
    ∃ M : Mounting Z.selected P.defaults charts copy hf incidents,
      PhysicalSelectedNativeLink.DefaultAdmission Z.selected P.defaults charts copy hf M ∧
      ∀ key, (M.front key).sections.pre = (sections key).pre ∧
        (M.front key).original.split = (a.released.placement (r key.val.1)).residual ∧
        (M.front key).divide = (a.released.placement (r key.val.1)).residual ∧
        ∀ v, (M.front key).original.labels ((M.front key).sections.pre v) = rows key v := by
  let : SFinite (a.released.placement (r 0)).labelMeasure :=
    labels_sFinite incidents σ hσ labelMeasure_eq (r 0)
  let : ∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure :=
    fun key => labels_sFinite incidents σ hσ labelMeasure_eq (r key.val.1)
  let : ∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure :=
    fun key => PhysicalReserveOpeningMeasure.separable (a.released.placement (r key.val.1)).labelMeasure
  choose front hfront using fun key =>
    PhysicalSelectedNativeFront.exists_front_of_nativeCarrier incidents σ hσ labelMeasure_eq
      (sections key) (rows key) (covariance key)
  obtain ⟨M, hM, admission⟩ :=
    MountedDefaultAdmission.exists_stageZero_mounting_at Z.selected charts copy hf P
      assigned hτ front readyBody
  refine ⟨M, admission, fun key => ?_⟩
  rw [hM key]
  exact hfront key

end QG.Scalar.Microscopic.PhysicalParityMounting
