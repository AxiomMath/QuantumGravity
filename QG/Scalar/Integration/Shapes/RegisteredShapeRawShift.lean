import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningShift
import QG.Scalar.Integration.Shapes.RegisteredShapeRawBudget

/-! The common centre acts on the completed continued signal at each
age, including every legal resident and departure outcome. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Microscopic.PhysicalRecoilMomentum (restore_add)
open private shift_preserving from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private translate_eq_restore recoilCentre_sub from QG.Scalar.Integration.Shapes.RegisteredShapeContinuedShift

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    {axis : ∀ j, Fin (dimension d j) → x.H.E}
    {large : ∀ j, 0 < j → threshold s < mass s j →
      BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)}
    (W : PartnerBody.Data x p d D τ C axis large)

variable (hexit : ∀ i, Body.project (exit i))

variable {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T exit hexit C axis W.axis)

/-- A spatial shift of the incident release acts on the same
continued section by pullback and the physical fibre translation. -/
theorem openingSignal_shift (Y : Space3) (u v : Lp x.H.E 2 release)
    (huv : ∀ᵐ p : ReleaseIndex ∂release, v p = u (p.1, p.2.1, p.2.2 - Y)) (z : Slot) (a : Signs) :
    ∀ᵐ q ∂ν, signal z a v q = translate x Y (signal z a u (q.1, q.2.1, q.2.2 - Y)) := by
  let : IsProbabilityMeasure L.μ := L.uniform.1
  have hc := ae_all_iff.mpr (B.openingComponent_shift s h rows Y u v huv)
  let shift := (MeasurePreserving.id L.μ).prod (shift_preserving (-Y))
  filter_upwards [openingSignal_continued A T exit W hexit B h rows z a v,
    shift.quasiMeasurePreserving.ae (openingSignal_continued A T exit W hexit B h rows z a u),
    Measure.quasiMeasurePreserving_snd.ae hc] with q hv hu ho
  change signal z a u (q.1,q.2 + (0,-Y)) =
    rawContinued A T exit C axis W.axis q.1 a z (q.2 + (0,-Y))
      (fun j => old j u (q.2 + (0,-Y))) at hu
  rw [recoilCentre_sub] at hu
  rw [hv, hu, translate_eq_restore]
  simp only [rawContinued, ho, ← restore_add]
  rw [add_comm Y (q.2.2 - Y), sub_add_cancel]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
