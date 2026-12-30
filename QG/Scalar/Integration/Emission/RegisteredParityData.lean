import QG.Scalar.Integration.Emission.RegisteredEarlyWidth
import QG.Scalar.Integration.Emission.RegisteredParityWidth
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityMounting

/-! The numerical roster of the original polygon bank determines the
mesh and width on the early and selected parts of the terminal feed. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical
open Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (FixedStageEarlyContacts SignedTail StageDesign)
open QG.Scalar.Microscopic.PhysicalSelectedNativeFront (OrderedSections SectionRead RowCovariance)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (Selection mountedInputs)
open QG.Scalar.Microscopic.PhysicalSelectedSource (Mounting)
open QG.Scalar.Microscopic.PhysicalStationaryLink (source)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeOpeningReads)
open QG.Scalar.Microscopic.PhysicalParityMounting (labels_sFinite)
open QG.Scalar.Binding.NativeAmbient (Eligible Row)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

universe u

/-- The original six-pair layout fixes the rounded mesh at this key. -/
def contactMesh (first : ℕ) (stage : ℕ → ℕ) (base : StageDesign) (design : ℕ → StageDesign)
    {σ : Schedule} {t : ScalarModel.BH.IdleLaw.Setting} (layout : QG.Scalar.Microscopic.LivePartnerLayout σ t) :
    ScalarModel.BH.IdleLaw.Mesh t :=
  if first ≤ t.1 then (design (stage t.1)).mesh layout (stage t.1) else base.mesh layout 0

/-- On the selected tail the parity filling uses the additional three
particles in the same shell budget. The prefix uses the stage-zero budget. -/
def contactWidth (first : ℕ) (stage : ℕ → ℕ) (base : StageDesign) (design : ℕ → StageDesign)
    (count : ℕ → ℝ) (j : ℕ) : ℝ :=
  if first ≤ j then width (stage j) (design (stage j)) (count (stage j) + 3)
  else width 0 base (count 0)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {H : Barrier} {B : Canonical.BH.System w f J H}
    {a : Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
    {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
    {D₀ : StageDesign} {n : ℕ} (charts : QG.Scalar.Microscopic.PhysicalShapeDyads.Family B n)
    (copy : Fin n) (hf : charts.floor ≤ B.clock.s.floor)

/-- Only the selected stage and its design enter the mesh comparison.
The layout proofs and the remaining contact choices are immaterial. -/
theorem contactMesh_eq {gap : ℕ → ℝ} {S : SignedTail.{u} B A q gap δ hmesh ready}
    (P : FixedStageEarlyContacts S 0 D₀) (s : Live B) (layout : QG.Scalar.Microscopic.LivePartnerLayout B.clock.s s.val) :
    contactMesh S.tail.floor S.tail.stage D₀ S.design layout =
      ((S.family P.defaults charts copy hf).table.atKey s).d := by
  unfold contactMesh
  split
  · rename_i hl
    rw [S.table_opening P.defaults charts copy hf s hl]
    rfl
  · rename_i he
    exact (P.family_slots_early charts copy hf s (Nat.lt_of_not_ge he)).2.symm

variable {available : ℕ → StageDesign → ℕ → Prop}
    {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
    (Z : Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
    (P : FixedStageEarlyContacts Z.selected.signed 0 D₀)
    (incidents : IncidentCalibration.OnInputs a)

local notation "T" => Z.selected.signed.family P.defaults charts copy hf
local notation "C" => contactWidth Z.selected.signed.tail.floor Z.selected.signed.tail.stage
    D₀ Z.selected.signed.design (fun k => (W k).count)

/-- A single mounting of the ordered rows at the native anchor supplies
the default admission certificate and both exact prices on all live keys.
The same finite prefix and the same parity tail feed the packed read. -/
theorem exists_priced_mounting
    (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (readyBody : ∀ j ≥ B.clock.s.floor, (W 0).Ready D₀ j)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ j d z, Eligible B j d z → SFinite (σ j d z))
    (labelMeasure_eq : (a.released.placement (r 0)).labelMeasure =
      QG.Scalar.Binding.NativePreplacement.measure a.read σ hσ)
    (sections : ∀ s : Live B, OrderedSections ((T).table.atKey s))
    (rows : ∀ s : Live B, SectionRead a T s)
    (covariance : ∀ (s : Live B) R (hR : 0 < R), BH.active R s.val.1 →
      RowCovariance a (sections s) (rows s) R hR) :
    let : SFinite (a.released.placement (r 0)).labelMeasure :=
      labels_sFinite incidents σ hσ labelMeasure_eq (r 0)
    let : ∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure :=
      fun s => labels_sFinite incidents σ hσ labelMeasure_eq (r s.val.1)
    let : ∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure :=
      fun s => QG.Scalar.Microscopic.PhysicalReserveOpeningMeasure.separable (a.released.placement (r s.val.1)).labelMeasure
    ∃ M : Mounting Z.selected P.defaults charts copy hf incidents,
      let G := source (nativeOpeningReads incidents) (mountedInputs Z P.defaults charts copy hf M)
      QG.Scalar.Microscopic.PhysicalSelectedNativeLink.DefaultAdmission Z.selected P.defaults charts copy hf M ∧
      ∀ s, (G s).bodies.τ = τ ∧ (G s).bodies.C = C s.val.1 ∧
        (G s).bodies.C ≤ r s.val.1 ^ (1 / 10 : ℝ) ∧
        (M.front s).sections.pre = (sections s).pre ∧
        (M.front s).original.split = (a.released.placement (r s.val.1)).residual ∧
        (M.front s).divide = (a.released.placement (r s.val.1)).residual ∧
        ∀ v, (M.front s).original.labels ((M.front s).sections.pre v) = rows s v := by
  let : SFinite (a.released.placement (r 0)).labelMeasure :=
    labels_sFinite incidents σ hσ labelMeasure_eq (r 0)
  let : ∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure :=
    fun s => labels_sFinite incidents σ hσ labelMeasure_eq (r s.val.1)
  let : ∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure :=
    fun s => QG.Scalar.Microscopic.PhysicalReserveOpeningMeasure.separable (a.released.placement (r s.val.1)).labelMeasure
  choose front hfront using fun s =>
    QG.Scalar.Microscopic.PhysicalSelectedNativeFront.exists_front_of_nativeCarrier incidents σ hσ labelMeasure_eq
      (sections s) (rows s) (covariance s)
  obtain ⟨M, hM, admission, early⟩ :=
    exists_stageZero_mounting_at_with_width Z.selected charts copy hf P assigned hτ front readyBody
  refine ⟨M, admission, fun s => ?_⟩
  obtain ⟨trim, price, bound⟩ :=
    mountedParityWidth Z P.defaults charts copy hf M (nativeOpeningReads incidents) early admission s
  refine ⟨trim, price, bound, ?_⟩
  rw [hM s]
  exact hfront s

end QG.Scalar.Integration.RegisteredEmission
