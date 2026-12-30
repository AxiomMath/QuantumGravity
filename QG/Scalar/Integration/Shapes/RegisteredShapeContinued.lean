import QG.Scalar.Integration.Shapes.RegisteredShapeSlots
import QG.Scalar.Integration.Shapes.RegisteredShapeSignalAngular
import QG.Scalar.Integration.Shapes.RegisteredShapeSignalShift
import QG.Scalar.Integration.Shapes.RegisteredShapeFourierAngular
import QG.Scalar.Integration.Shapes.RegisteredShapeFourierShift

/-! Before the field, the three actions can be checked at the original
continued sections in position space, prior to the Fourier transform,
the two character sums, the radial integrals and the Fock insertion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.EmissionSpace (Residual)
open Canonical.PolygonView (arm)
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open ShapeGrid
open RegisteredClockBlocks
open private jointTurn from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private inverseRotation from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {c : Constants} {IZ : Iso completedHilbert completedHilbert} {C : ℝ} {N : ℕ}
    (D : RawCopies (elementaryInputs c).witness IZ C N)
    (s : Schedule) (μ : Measure Front.Fine) (q : D.Key)
    (keys : D.KeySupport q) (U : D.Signals μ q)

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot
local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "frameSpace" => (D.μ q).prod (volume : Measure Four)
local notation "allowed" => lineKeyInput c s μ (D.s q)
local notation "T" => QG.Scalar.Microscopic.RecoilTransform.canonical completedHilbert

attribute [local instance] frame

/-- Apply the same signed recoil transform on each frame and slot. -/
def transformed : D.Signals μ q :=
  fun z e => (frameFourier X (D.μ q) T).comp (U z e)

theorem transformed_norm (z : Slot) (e : Canonical.PartnerFrame.Signs)
    (u : Lp completedHilbert.E 2 release) :
    ‖D.transformed μ q U z e u‖ = ‖U z e u‖ :=
  frameFourier_norm X (D.μ q) T (U z e u)

/-- Shift of the recoil centre, scalar sign on the reversed label,
and simultaneous rotation of frame, centre and residual field. -/
structure ContinuedActions : Prop where
  shift : ∀ (Y : Space3) (u v : Lp completedHilbert.E 2 release), allowed u →
    (∀ᵐ p : ReleaseIndex ∂release, v p = u (p.1,p.2.1,p.2.2 - Y)) →
    ∀ z e, ∀ᵐ p ∂frameSpace,
      U z e v p = translate X Y (U z e u (p.1,p.2.1,p.2.2 - Y))
  scalar : ∀ (u v : Lp completedHilbert.E 2 release), allowed u →
    (∀ᵐ p : ReleaseIndex ∂release, v p = sgn (u (Front.reverse p.1,p.2))) →
    ∀ z e, ∀ᵐ p ∂frameSpace, U z e v p = sgn (U z (e.1,!e.2) u p)
  rotation : ∀ (L : Lorentz) (hL : L.L (1,0) = (1,0)) (u v : Lp completedHilbert.E 2 release),
    allowed u → (∀ᵐ p : ReleaseIndex ∂release, v p =
      (X).F.boost L (u (p.1,p.2.1,(restLift L hL).momentum.symm p.2.2))) →
    ∀ z e, ∀ᵐ p ∂frameSpace, U z e v p = (X).F.boost L
      (U z e u (jointTurn (inverseRotation (QG.Scalar.Binding.vacancyLorentzRotation L hL)) p))

local notation "R" => D.transformed μ q U
local notation "coef" => D.packedSignal μ q keys R

/-- Pass the tests through the full raw synthesis. This uses one
position-space budget for all slots and both signs at once. -/
theorem tests_of_continued
    (budget : ∀ u, allowed u → ∀ S : Finset Slot, (∑ z ∈ S, ∑ e, ‖U z e u‖ ^ 2) ≤ ‖u‖ ^ 2)
    (residual : ∀ u, allowed u → ∀ z e j, Residual X QG.Scalar.Binding.radiusCalibration (D.s q) (D.μ q)
      (D.initial q) (D.mesh q).partner (D.τ q) (D.C q)
      ⇑(signedRecoil X (D.packed q) (fun j => (keys j).1) (fun a => R z a u) e j))
    (gram : ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
      ∀ u v, allowed u → allowed v → ⟪coef z u, coef z' v⟫_ℂ = 0)
    (actions : D.ContinuedActions s μ q U) :
    D.SignalTests s μ q keys R := by
  refine ⟨?_, residual, gram, ?_, ?_, ?_⟩
  · intro u hu S
    simpa only [transformed_norm] using budget u hu S
  · intro Y u v hu hv z
    exact signalCoefficient_shift X (D.shapes q) (D.mesh q) z (fun j => (keys j).1) (R z)
      u v Y (fun e => frameFourier_shift X (D.μ q) T _ _ Y (actions.shift Y u v hu hv z e))
  · intro u v hu hv z
    exact signalCoefficient_sign X (D.shapes q) (D.mesh q) z (fun j => (keys j).1) (R z) u v
      (fun e => frameFourier_sign X (D.μ q) T (actions.scalar u v hu hv z e))
  · intro L hL u v hu hv z
    exact signalCoefficient_rotation X (D.shapes q) (D.mesh q) z (fun j => (keys j).1) (R z)
      u v (D.uniform q) L hL (fun e => frameFourier_rotation X (D.μ q) T (D.uniform q) L hL
        (actions.rotation L hL u v hu hv z e))

end QG.Scalar.Integration.RegisteredEmission.RawCopies
