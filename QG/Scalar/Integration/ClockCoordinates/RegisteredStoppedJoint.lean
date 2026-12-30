import QG.Scalar.Integration.ClockCoordinates.RegisteredStoppedLine
import QG.Scalar.Integration.ClockLines.RegisteredLineOrdering
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCovariance
import QG.Scalar.Integration.ClockLines.RegisteredLineCharge

/-! Read a whole joint Fourier field through the original clock put.
The interval is absorbed by the trimmed input before extraction. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.OccupiedEnlargement (travel)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)

open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.OccupiedRecoilCharacter (MomentumLaw)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {c : Constants} {μ : Measure Front.Fine}

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "joint" => μ.prod (volume : Measure (ℝ × ℝ × Space3))

section Joint

variable {j : ℕ} (D : LineData completedHilbert (Z.H j) μ) (rev : Z.Reverses c j)

local notation "tr" => D.transform X Z.s j (residual X) (Canonical.ReleasedColumn.TravelSplit.regroup (travel X j)) (Z.put j) rev.place

/-- Both Fourier fields before binding and placement, from the same
stopped row and the same original block. -/
def stoppedJoint (side : Bool) : completedHilbert.E →L[ℂ] Carrier X μ :=
  (tr side).comp (Z.put j).toContinuousLinearMap.adjoint

local notation "field" => Z.stoppedJoint D rev

/-- Reversal and the positive actions suffice. The actual age cut is
kept separate from the exchange of the two clock halves. -/
structure StoppedActions : Prop where
  trim : ∀ side v, tr side (Z.markedInterval ⟨j,side,false,0⟩ v) = tr side v
  opposite : ∀ v, ∀ᵐ p : JointIndex ∂joint,
    field false v p = (X).θ.boundary.symmetry.mate (field true ((X).θ.boundary.symmetry.mate v) (p.1,p.2.1,p.2.2.1,-p.2.2.2))
  momentum : MomentumLaw X (residual X) (field true)
  scalar : ∀ v, ∀ᵐ p : JointIndex ∂joint,
    field true ((X).θ.boundary.symmetry.sign v) p = (X).θ.boundary.symmetry.sign (field true v (Front.reverse p.1,p.2))
  rotation : ∀ (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) v, ∀ᵐ p : JointIndex ∂joint,
    field true ((X).F.boost L v) p = (X).F.boost L
      (field true v (p.1,p.2.1,p.2.2.1,(restLift L hL).momentum.symm p.2.2.2))

end Joint

variable {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S n)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
    (hpos : ∀ j, 0 < μ {q | q.1.1 = j}) {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp completedHilbert.E 2 (μ.prod (volume : Measure ℝ)))
    (D : ∀ j, Z.s.floor ≤ j → LineData completedHilbert (Z.H j) μ)
    (rev : ∀ j ≥ Z.s.floor, Z.Reverses c j)

local notation "axis" => orderedRead (QG.Scalar.Binding.OccupiedReserve.marked T) μ hrev hpos entries
local notation "raw" => Z.rawLineRead (Z.stoppedLine T μ hrev hpos entries D rev)

theorem rawLineRead_active (a : Cell) (hj : Z.s.floor ≤ a.dyad)
    (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)
    (H : Z.StoppedActions (D a.dyad hj) (rev a.dyad hj)) (v : (X).H.E) :
    (show Between (X).H (QG.Scalar.Binding.OccupiedSynthesis.E c n a) from raw a) v = lineCoefficient X μ (residual X) a QG.Scalar.Binding.radius.b (axis a ha) (floor n)
      (Z.stoppedJoint (D a.dyad hj) (rev a.dyad hj) a.positive v) := by
  simp only [rawLineRead, stoppedLine, orderedLine, dite_eq_left (And.intro hj ha)]
  exact congrArg (lineCoefficient X μ (residual X) a QG.Scalar.Binding.radius.b (axis a ha) (floor n))
    (H.trim a.positive ((Z.put a.dyad).toContinuousLinearMap.adjoint v))

theorem rawLineRead_inactive (a : Cell)
    (ha : ¬ (Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty))
    (v : (X).H.E) : (show Between (X).H (QG.Scalar.Binding.OccupiedSynthesis.E c n a) from raw a) v = 0 := by
  simp only [rawLineRead, stoppedLine, orderedLine, dite_eq_right ha]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
