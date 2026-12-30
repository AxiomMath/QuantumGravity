import QG.Scalar.Integration.Shapes.RegisteredShapeRawArm
import QG.Scalar.Integration.Shapes.RegisteredShapeRawGramTransfer

/-! Orthogonality survives the recoil transform and signed polygon
read because each label has one fixed closed range over all centres. -/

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
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic
open scoped Topology Matrix.Norms.L2Operator

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "T" => QG.Scalar.Microscopic.StationaryExterior.data G M Z E clearance decay

open Canonical.PolygonView (arm Chart Shapes)
open Canonical.BH.IdleLaw (polygonMeasure)
open PhysicalPolygonResidualSupport (Windows)

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    (W : OriginalAxes x H p d D τ C)

local notation "fieldAt" => rawContinued A T exit C W.axis W.partner.axis

variable (floor : 25 ≤ s.1) (hw : Windows s C) (band : s.2.1 ≤ 2.1 * r s.1)
    (entry : mass s m ≤ 2 * s.2.1)

variable (hexit : ∀ i, Body.project (exit i))

variable {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T exit hexit C W.axis W.partner.axis)

local notation "R" => QG.Scalar.Microscopic.RecoilTransform.canonical x.H

local instance : IsProbabilityMeasure L.μ := L.uniform.1

variable {shape : Shape41 → Order} {chart : Chart s L.μ shape} {pack : Packed s}
    (shapes : Shapes chart pack) (keys : ∀ j, MemLp (pack.key j) 2 volume)

local notation "V" => fun z a => (frameFourier x L.μ R).comp (signal z a)
local notation "coef" => fun z => signalCoefficient x shapes d z keys ((V) z)

include floor hw band entry in
/-- Distinct labels on one arm are orthogonal on the full release
space, including the two independent sets of signed reads. -/
theorem openingSignal_exterior_gram (z z' : Slot) (ne : z ≠ z') (ha : arm z = arm z')
    (u v : Lp x.H.E 2 release) : ⟪(coef) z u, (coef) z' v⟫_ℂ = 0 := by
  let image : Set x.H.E :=
    {w | ∃ g a q f, w = fieldAt g a z' q f}
  let K := Submodule.span ℂ image
  have left (a : Signs) : ∀ᵐ q ∂ν, signal z a u q ∈ Kᗮ := by
    filter_upwards [openingSignal_continued A T exit W.partner hexit B h rows z a u] with q hq
    rw [hq]
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hK : K ≤ (innerSL ℂ (fieldAt q.1 a z q.2 (fun j => old j u q.2))).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g', a', q', f', rfl⟩
      exact rawContinued_same_arm A exit G M Z E clearance decay W floor hw band entry
        z z' ne ha q.1 g' a a' q.2 q' _ f'
    exact fun _ hy => hK hy
  have right (a : Signs) : ∀ᵐ q ∂ν, signal z' a v q ∈ Kᗮᗮ := by
    filter_upwards [openingSignal_continued A T exit W.partner hexit B h rows z' a v] with q hq
    exact K.le_orthogonal_orthogonal (Submodule.subset_span ⟨q.1, a, q.2, _, hq⟩)
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [signalCoefficient_frameFourier_mem x shapes d z keys (signal z)
    R u Kᗮ K.isClosed_orthogonal left, signalCoefficient_frameFourier_mem x shapes d z' keys
      (signal z') R v Kᗮᗮ Kᗮ.isClosed_orthogonal right] with q hq hq'
  exact (Submodule.mem_orthogonal _ _).mp hq' _ hq

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
