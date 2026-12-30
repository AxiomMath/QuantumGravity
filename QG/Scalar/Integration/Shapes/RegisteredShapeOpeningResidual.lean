import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningMomentum
import QG.Scalar.Integration.Shapes.RegisteredShapeRawRest
import QG.Scalar.Integration.Shapes.RegisteredShapeRawRestTransfer
import QG.Scalar.Integration.Shapes.RegisteredShapeRawVisit

/-! The four-band residual enclosure for the original stationary
exterior. The price atom excludes higher residents before restoration. -/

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

open private zero_mass_le from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedLowResidual
open private supportedSpace from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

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

local notation "R" => QG.Scalar.Microscopic.RecoilTransform.canonical x.H

variable (gap : ∀ j ≤ m, threshold s < mass s j → LargeBodyReads.Separation s (mass s j) C)

/-- Spurious labels and levels above the original price atom vanish
at every frame and spacetime point. -/
theorem rawContinued_resident_zero (i : Fin 2) {j k : ℕ}
    (invalid : ¬ (0 < j ∧ k < dimension d j ∧ j ≤ m))
    (g : Mat3) (a : Signs) (q : Four) (v : Fin n → x.H.E) :
    rawContinued A T exit C axis W.axis g a (.resident i j k) q v = 0 := by
  simp only [rawContinued, rawJoined_resident_zero A exit G M Z E clearance decay i invalid,
    map_zero, Finset.sum_const_zero]

include gap in
/-- The low alternative tests the entire residual. The high alternative
uses the actual remaining level and all four bands of this same body. -/
theorem rawContinued_allowed (g : Mat3) (a : Signs) (z : Slot) (q : Four) (v : Fin n → x.H.E) :
    BodyPlacement.Supported x (rawContinued A T exit C axis W.axis g a z q v)
      (fun _ k σ => EmissionRest.Allowed c p s m d.partner τ C k σ) := by
  rcases le_or_gt (mass s z.amount) (threshold s) with small | high
  · have low := rawPlace_lowRest d C axis W.axis z small q.2
      (fun l => rawJoined A T exit g a z l q.1 v)
    intro r
    filter_upwards [low r] with k hk σ hn
    exact Or.inl (hk σ hn)
  cases z with
  | departed i t => exact (not_lt_of_ge (zero_mass_le s) high).elim
  | resident i j k =>
    by_cases valid : 0 < j ∧ k < dimension d j ∧ j ≤ m
    · have upper := rawPlace_high_supported W i ⟨k,valid.2.1⟩ valid.1 high (gap j valid.2.2 high)
        q.2 (fun l => rawJoined A T exit g a (.resident i j k) l q.1 v)
      intro r
      filter_upwards [upper r] with y hy σ hn
      exact Or.inr ⟨j, valid.2.2, high, hy σ hn⟩
    · rw [rawContinued_resident_zero A exit G M Z E clearance decay W i valid]
      exact (supportedSpace x _).zero_mem

local instance originalFrames : IsProbabilityMeasure L.μ := L.uniform.1

include gap in
/-- Every original signed radial read has the physical carrier, total
momentum and residual multipliers, with no restriction on the incident
release vector or on the slot. -/
theorem openingSignal_exterior_residual (floor : 8 ≤ s.1)
    (p₀ : Packed s) (keys : ∀ j, MemLp (p₀.key j) 2 volume)
    (u : Lp x.H.E 2 release) (z : Slot) (e : Signs) (j : Fin p₀.n) :
    EmissionSpace.Residual x p s L.μ m d.partner τ C
      ⇑(signedRecoil x p₀ keys (fun a => frameFourier x L.μ R (signal z a u)) e j) := by
  refine signedRecoil_frameFourier_residual x p m d.partner τ C p₀ keys R
    (fun a => signal z a u) ?_ e j ?_
  · intro a
    filter_upwards [openingSignal_continued A T exit W hexit B h rows z a u] with q hq
    rw [hq]
    exact rawContinued_allowed A exit G M Z E clearance decay W gap _ _ _ _ _
  · exact signedRecoil_totalMomentum x p₀ keys _ (fun a =>
      openingSignal_momentum A T exit W hexit B h rows floor z a u) e j

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
