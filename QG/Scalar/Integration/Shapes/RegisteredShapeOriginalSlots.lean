import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalOpening
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningGram
import QG.Scalar.Integration.Shapes.RegisteredShapeRawShift
import QG.Scalar.Integration.Shapes.RegisteredShapeRaw
import QG.Scalar.Integration.Shapes.RegisteredShapeContinued

/-! The six tests at a physical opening of the original grid. The
construction of the positive series uses the original frame and
the full label and recoil law, before registration of either field. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open RegisteredClockBlocks (LineFlights LineResolution lineKeyInput)
open RawCopies (initialIndex)
open private windows from QG.Scalar.Integration.Shapes.RegisteredShapeRaw

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {Z : RegisteredClockBlocks} {n N : ℕ}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ] [IsSeparable μ]
    (R : Family P.active n N) (q : Fin n) (floor : ∀ t : P.Live, N ≤ t.val.1)
    (d : ∀ t : P.Live, Mesh t.val) (τ : ℝ) (C : ℕ → ℝ)
    (cost : ∀ t : P.Live, C t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ))
    (C₀ : ℝ) (small : τ ≤ 1/2048)
    (entry : ∀ t : P.Live, mass t.val (initialIndex (d t) P.stopped) ≤ 2 * t.val.2.1)
    (mesh_le : ∀ t : P.Live, (d t).C ≤ C t.val.1)
    (U : ∀ t : P.Live, OriginalOpening (elementaryInputs c).witness P.H P.F (d t)
      (initialIndex (d t) P.stopped))
    (W : ∀ t : P.Live, OriginalAxes (elementaryInputs c).witness P.H QG.Scalar.Binding.radiusCalibration
      (d t) (QG.Scalar.Microscopic.physicalPartnerFrame frameHaar_uniform P.H) τ (C t.val.1))
    (read : ∀ t : P.Live, OpeningRead P μ (U t))

local notation "D" => R.raw q floor d τ C cost C₀ small entry
local notation "Slot" => ScalarModel.BH.IdleLaw.Slot
local notation "X" => (elementaryInputs c).witness
local notation "above[" t "]" => original_entry_high (P := P) t (d t)
    (R.scalarFloor.trans (floor t)) ((mesh_le t).trans (cost t))

/-- Sum the complementary and occupied terms of the same physical
walk, retaining the four actions separately until the transform. -/
def originalSignals (t : P.Live) : (D).Signals μ t :=
  P.openingSignal t.val (read t).measurable (read t).rows
    ((U t).response (W t) (above[t]).1)

local notation "signal" => R.originalSignals q floor d τ C cost C₀ small entry mesh_le U W read
local notation "keys" => R.key_laws q floor

/-- The common grid supplies the dyad floor, live mass, log, mesh
and key windows, and the rounded initial energy at this very opening. -/
theorem original_tests (reverse : MeasurePreserving Front.reverse μ μ) (t : P.Live) :
    (D).SignalTests Z.s μ t (keys t) ((D).transformed μ t (signal t)) := by
  let a := U t
  let Y := a.exit (above[t]).1
  let A := a.order.admission
  let T := QG.Scalar.Microscopic.StationaryExterior.data a.contact a.allocation a.design a.exterior a.clearance a.decay
  let V := W t
  let h := (read t).measurable
  let rows := (read t).rows
  have late : 25 ≤ t.val.1 := (by decide : 25 ≤ 100).trans (R.scalarFloor.trans (floor t))
  refine (D).tests_of_continued Z.s μ t (keys t) (signal t) ?_ ?_ ?_ ⟨?_, ?_, ?_⟩
  · exact fun u _ => openingSignal_exterior_budget A Y.Z a.contact a.allocation a.design
      a.exterior a.clearance a.decay V.partner V.unit Y.resolve.1 Y.resolve.2.1
      (above[t]).2 P h rows u
  · exact fun u _ => openingSignal_exterior_residual A Y.Z a.contact a.allocation a.design
      a.exterior a.clearance a.decay V.partner Y.resolve.1 P h rows
      (fun j _ hj => V.geometry.separation ⟨j,hj⟩) ((by decide : 8 ≤ 25).trans late)
      (R.packed q floor t) (fun i => (keys t i).1) u
  · exact fun z z' ne ha u v _ _ => openingSignal_exterior_gram A Y.Z a.contact a.allocation
      a.design a.exterior a.clearance a.decay V late (windows R floor C cost t) (P.band t).2
      (entry t) Y.resolve.1 P h rows (R.shapes q floor t) (fun i => (keys t i).1) z z' ne ha u v
  · exact fun y u v _ => openingSignal_shift A T Y.Z V.partner Y.resolve.1 P h rows y u v
  · exact fun u v _ => openingSignal_exterior_sign A a.contact a.allocation a.design
      a.exterior a.clearance a.decay Y V P h rows reverse (read t).signKets (read t).signRight u v
  · exact fun L hL u v _ => openingSignal_exterior_rotation A a.contact a.allocation a.design
      a.exterior a.clearance a.decay Y V P h rows L hL ((read t).rotateKets L hL)
        ((read t).rotateRight L hL) u v

variable {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)} (Y : LineResolution A g hg b V)

include Y in
/-- A positive slot operator on every key and its literal original
series, selected before either registered cut. -/
theorem exists_original_lineSlots :
    ∃ L : (D).LineSlots Z.s μ, ∀ t hj u, lineKeyInput c Z.s μ ((D).s t) u →
      letI : IsProbabilityMeasure ((D).μ t) := ((D).uniform t).1
      ∃ f : Slot → completedHilbert.E, HasSum f (L.put t hj u) ∧
        ∀ z, Column X ((D).chart t) z
          ((D).packedSignal μ t (keys t) ((D).transformed μ t (signal t)) z u) (f z) :=
  (D).exists_lineSlots Y R.scalarFloor (windows R floor C cost) keys
    (fun t => (D).transformed μ t (signal t))
    (R.original_tests q floor d τ C cost C₀ small entry mesh_le U W read Y.reversal)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family
