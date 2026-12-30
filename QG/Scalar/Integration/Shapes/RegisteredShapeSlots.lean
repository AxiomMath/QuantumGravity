import QG.Scalar.Integration.ClockLines.RegisteredLineSlots
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyStable
import QG.Scalar.Integration.Shapes.RegisteredShapeAction
import QG.Scalar.Integration.Shapes.RegisteredShapeTranslate
import QG.Scalar.Integration.Shapes.RegisteredShapeSeries

/-! From the four transformed signals to the physical slot map on the
original release measure. Each input uses only its own positive key. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.PolygonView (arm)
open Canonical.EmissionSpace (Residual)
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (scalarClockBand_of_index)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open ShapeGrid (Column Signal CoefficientRotation CoefficientSign signalCoefficient signedRecoil)
open RegisteredClockBlocks

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {c : Constants} {IZ : Iso completedHilbert completedHilbert} {C : ℝ} {N : ℕ}
    (D : RawCopies (elementaryInputs c).witness IZ C N)

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot
local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "release[" μ "]" => Measure.prod μ (volume : Measure (ℝ × Space3))

/-- The radial laws supplied by the timed bank on its original packing. -/
def KeySupport (q : D.Key) : Prop :=
  ∀ j, MemLp ((D.packed q).key j) 2 volume ∧
    ∀ᵐ ζ ∂(volume : Measure ℝ), ζ ∉ Icc (reserve (D.s q) / 2) (2 * reserve (D.s q)) →
      (D.packed q).key j ζ = 0

abbrev Signals (μ : Measure Front.Fine) (q : D.Key) :=
  Slot → Canonical.PartnerFrame.Signs → Lp completedHilbert.E 2 release[μ] →L[ℂ] Signal X (D.μ q)

variable (s : Schedule) (μ : Measure Front.Fine) (q : D.Key) (keys : D.KeySupport q)
    (R : D.Signals μ q)

local instance frame (q : D.Key) : IsProbabilityMeasure (D.μ q) := (D.uniform q).1

def packedSignal (z : Slot) :
    Lp completedHilbert.E 2 release[μ] →L[ℂ] Lp completedHilbert.E 2 (polygonMeasure (D.μ q)) :=
  signalCoefficient X (D.shapes q) (D.mesh q) z (fun j => (keys j).1) (R z)

local notation "allowed" => lineKeyInput c s μ (D.s q)
local notation "coef" => D.packedSignal μ q keys R

/-- The signed signal tests at a single raw opening. The Gram test
uses distinct labels on one arm only. All input conditions concern
the original coefficient before either of the registrations. -/
structure SignalTests : Prop where
  budget : ∀ u, allowed u → ∀ S : Finset Slot, (∑ z ∈ S, ∑ e, ‖R z e u‖ ^ 2) ≤ ‖u‖ ^ 2
  residual : ∀ u, allowed u → ∀ z e j, Residual X QG.Scalar.Binding.radiusCalibration (D.s q) (D.μ q)
    (D.initial q) (D.mesh q).partner (D.τ q) (D.C q)
    ⇑(signedRecoil X (D.packed q) (fun j => (keys j).1) (fun a => R z a u) e j)
  gram : ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
    ∀ u v, allowed u → allowed v → ⟪coef z u, coef z' v⟫_ℂ = 0
  shift : ∀ (Y : Space3) (u v : Lp completedHilbert.E 2 release[μ]), allowed u →
    (∀ᵐ p : ReleaseIndex ∂release[μ], v p = u (p.1,p.2.1,p.2.2 - Y)) →
    ∀ z, ∀ᵐ p ∂polygonMeasure (D.μ q),
      coef z v p = lineCharacters.val Y p.2.1 • translate X Y (coef z u p)
  scalar : ∀ (u v : Lp completedHilbert.E 2 release[μ]), allowed u →
    (∀ᵐ p : ReleaseIndex ∂release[μ], v p = sgn (u (Front.reverse p.1,p.2))) →
    ∀ z, CoefficientSign (x := X) (D.chart q) (coef z u) (coef z v)
  rotation : ∀ (L : Lorentz) (hL : L.L (1,0) = (1,0)) (u v : Lp completedHilbert.E 2 release[μ]), allowed u →
    (∀ᵐ p : ReleaseIndex ∂release[μ], v p =
      (X).F.boost L (u (p.1,p.2.1,(restLift L hL).momentum.symm p.2.2))) →
    ∀ z, CoefficientRotation (x := X) L hL (coef z u) (coef z v)

variable {μ}

private theorem rotation {z : Slot} {U V : Lp completedHilbert.E 2 (polygonMeasure (D.μ q))}
    {a b : completedHilbert.E} (late : 100 ≤ (D.s q).1)
    (h : Column X (D.chart q) z U a) (h' : Column X (D.chart q) z V b)
    (L : Lorentz) (hL : L.L (1,0) = (1,0))
    (hC : CoefficientRotation (x := X) L hL U V) : (X).F.boost L a = b := by
  have C := D.ordered q
  have tt := D.readsTT q
  have band := scalarClockBand_of_index (D.chart q) late
  obtain ⟨ι, countable, P, i, window, eq⟩ := D.physical q
  rw [eq] at h h' C tt band
  exact ShapeGrid.Column.rotation_of_physicalChart P i window (D.uniform q) h h' C tt band L hL hC

variable {Z : RegisteredClockBlocks} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}
    (Y : LineResolution A g hg b V)

include Y in
/-- Assemble the original positive slots. In addition to the actions and
the reflected Gram, retain the literal ordered series on each key. -/
theorem exists_lineSlots (late : 100 ≤ N) (hw : ∀ q, Windows (D.s q) (D.C q))
    (support : ∀ q, D.KeySupport q) (signals : ∀ q, D.Signals μ q)
    (tests : ∀ q, D.SignalTests Z.s μ q (support q) (signals q)) :
    ∃ L : D.LineSlots Z.s μ, ∀ q hj u, lineKeyInput c Z.s μ (D.s q) u →
      ∃ f : Slot → completedHilbert.E, HasSum f (L.put q hj u) ∧
        ∀ z, Column X (D.chart q) z (D.packedSignal μ q (support q) (signals q) z u) (f z) := by
  have age (q : D.Key) := late.trans (D.floor q)
  have operators (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1) :
      ∃ T : Lp completedHilbert.E 2 release[μ] →L[ℂ] completedHilbert.E,
        (∀ u, ‖T u‖ ≤ ‖u‖) ∧ ∀ u, lineKeyInput c Z.s μ (D.s q) u →
          T u ∈ closure (Submodule.span ℂ (D.forward q) : Set (X).H.E) ∧
          ∃ f : Slot → completedHilbert.E, HasSum f (T u) ∧
            ∀ z, Column X (D.chart q) z (D.packedSignal μ q (support q) (signals q) z u) (f z) := by
    obtain ⟨K, range, bound, fixed⟩ := exists_lineKeyProjection D Y q hj
    exact D.exists_signal_sum q (support q) (signals q) (age q) (hw q)
      _ K range bound fixed (tests q).budget (tests q).residual (tests q).gram
  choose T norm out using operators
  refine ⟨⟨T, fun q hj u _ => norm q hj u, ?_, ?_, ?_, ?_, ?_⟩,
    fun q hj u hu => (out q hj u hu).2⟩
  · intro q hj u hu
    exact closure_mono (Submodule.span_mono (D.forward_subset q)) (out q hj u hu).1
  · intro q hj u v hu hv
    exact D.forward_apart q (hw q) (scalarClockBand_of_index _ (age q)) (support q)
      (out q hj u hu).1 (out q hj v hv).1
  · intro q hj y u v hu hv
    obtain ⟨_, su, cu⟩ := (out q hj u hu).2
    obtain ⟨_, sv, cv⟩ := (out q hj v (lineKeyInput_shift D Y q hj y u v hu hv)).2
    exact sv.unique ((su.mapL (translate X y)).congr_fun fun z =>
      ((cu z).translate (cv z) (D.uniform q) (D.ordered q) (D.readsTT q)
        (scalarClockBand_of_index _ (age q)) y ((tests q).shift y u v hu hv z)).symm)
  · intro q hj u v hu hv
    obtain ⟨_, su, cu⟩ := (out q hj u hu).2
    obtain ⟨_, sv, cv⟩ := (out q hj v (lineKeyInput_scalar D Y q hj u v hu hv)).2
    exact sv.unique ((su.mapL (sgn).toLinearIsometry.toContinuousLinearMap).congr_fun fun z =>
      ((cu z).sign (cv z) (D.uniform q) (D.ordered q) (D.readsTT q)
        (scalarClockBand_of_index _ (age q)) ((tests q).scalar u v hu hv z)).symm)
  · intro q hj L hL u v hu hv
    obtain ⟨_, su, cu⟩ := (out q hj u hu).2
    obtain ⟨_, sv, cv⟩ := (out q hj v (lineKeyInput_rotation D Y q hj L hL u v hu hv)).2
    exact sv.unique ((su.mapL ((X).F.boost L).toLinearIsometry.toContinuousLinearMap).congr_fun
      fun z => (D.rotation q (age q) (cu z) (cv z) L hL ((tests q).rotation L hL u v hu hv z)).symm)

end QG.Scalar.Integration.RegisteredEmission.RawCopies
