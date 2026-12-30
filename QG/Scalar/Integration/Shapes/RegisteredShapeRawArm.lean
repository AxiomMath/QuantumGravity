import QG.Scalar.Integration.Shapes.RegisteredShapeRawDistinct
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningResidual

/-! Same-arm orthogonality at independent proper frames, times and
spatial centres. The stationary entry bounds both remaining masses. -/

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
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    (W : OriginalAxes x H p d D τ C)

local notation "fieldAt" => rawContinued A T exit C W.axis W.partner.axis

variable (floor : 25 ≤ s.1) (hw : Windows s C) (band : s.2.1 ≤ 2.1 * r s.1)
    (entry : mass s m ≤ 2 * s.2.1)

include floor hw band entry

/-- Each spent arm determines its whole label. On a live arm the
initial price together with the two digit tests separates all pairs. -/
theorem rawContinued_same_arm (z z' : Slot) (ne : z ≠ z') (ha : arm z = arm z')
    (g g' : Mat3) (a a' : Signs) (q q' : Four) (v v' : Fin n → x.H.E) :
    ⟪fieldAt g a z q v, fieldAt g' a' z' q' v'⟫_ℂ = 0 := by
  have cap {j : ℕ} (hj : j ≤ m) : mass s j ≤ 4.2 * r s.1 :=
    (mass_mono P.spacingPositive.le hj).trans (entry.trans (by linarith only [band]))
  cases z with
  | departed i t =>
    cases z' with
    | resident => cases ha
    | departed i' t' =>
      cases ha
      exact (ne rfl).elim
  | resident i j k =>
    cases z' with
    | departed => cases ha
    | resident i' j' k' =>
      cases ha
      by_cases valid : 0 < j ∧ k < dimension d j ∧ j ≤ m
      swap
      · rw [rawContinued_resident_zero A exit G M Z E clearance decay W.partner i valid,
          inner_zero_left]
      by_cases valid' : 0 < j' ∧ k' < dimension d j' ∧ j' ≤ m
      swap
      · rw [rawContinued_resident_zero A exit G M Z E clearance decay W.partner i valid',
          inner_zero_right]
      have diff : (j,k) ≠ (j',k') := by
        rintro h
        cases h
        exact ne rfl
      exact W.distinct floor hw i ⟨k,valid.2.1⟩ ⟨k',valid'.2.1⟩ valid.1 valid'.1
        (cap valid.2.2) (cap valid'.2.2) diff q.2 q'.2
        (fun l => rawJoined A T exit g a (.resident i j k) l q.1 v)
        (fun l => rawJoined A T exit g' a' (.resident i j' k') l q'.1 v')

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
