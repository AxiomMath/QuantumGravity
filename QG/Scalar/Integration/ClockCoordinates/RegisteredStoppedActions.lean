import QG.Scalar.Integration.ClockCoordinates.RegisteredStoppedJoint
import QG.Scalar.Integration.ClockLines.RegisteredLineMomentum
import QG.Scalar.Integration.ClockLines.RegisteredLineOpposite
import QG.Scalar.Integration.ClockLines.RegisteredLineScalar
import QG.Scalar.Integration.ClockLines.RegisteredLineSpin
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysisCovariance

/-! The marked ordering and the two original clock signs give all
four symmetries of the occupied coefficient read before installation. -/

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
open QG.Scalar.Binding.MovingDigitSupply (digits digits_pos)
open QG.Scalar.Binding.MovingCellCoefficients (State)
open QG.Scalar.Binding.MovingCellSections (curry)
open QG.Scalar.Binding.OccupiedActions (AnalysisCovariance momentumPreimage_measurable)
open private momentum_zero sign_zero mate_zero from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysisCovariance

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {c : Constants}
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

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "live" => Z.rawLineRead_active T μ hrev hpos entries D rev
local notation "emptyRead" => Z.rawLineRead_inactive T μ hrev hpos entries D rev
local notation "jointAt" => fun j hj => Z.stoppedJoint (D j hj) (rev j hj)

private theorem rotate_congr {x : Realized c} {a : Cell} {first d : ℕ}
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) {w w' v v' : State a c first d}
    (hw : w = w') (hv : v = v')
    (h : curry x w' = QG.Scalar.Binding.MovingAttachmentRotation.sectionRotate x a L hL d (curry x v')) :
    curry x w = QG.Scalar.Binding.MovingAttachmentRotation.sectionRotate x a L hL d (curry x v) :=
  hw.symm ▸ hv.symm ▸ h

set_option maxHeartbeats 2000000 in
/-- Receive only the positive joint actions and reversal. All axes
are the actual ordered reads on this one marked reserve. -/
theorem stoppedLine_covariance (H : ∀ j hj, Z.StoppedActions (D j hj) (rev j hj)) :
    AnalysisCovariance (x := X) (n := n) raw where
  momentum U hU a v := by
    by_cases ha : Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let h := H a.dyad ha.1
      rw [live a ha.1 ha.2 h, live a ha.1 ha.2 h]
      exact lineCoefficient_momentum X μ (residual X) a QG.Scalar.Binding.radius.b (axis a ha.2)
        (floor n) ha.2.1 ha.2.2 _ _ (momentumPreimage_measurable (c := c) hU)
        (fieldMomentum X μ (residual X) (jointAt a.dyad ha.1) h.opposite
          (QG.Scalar.Binding.OccupiedResidualSplit.mate X) h.momentum a.positive U hU v)
    · rw [emptyRead a ha, emptyRead a ha]
      exact (momentum_zero (x := X) (momentumPreimage_measurable (c := c) hU)).symm
  scalar a v := by
    by_cases ha : Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let h := H a.dyad ha.1
      rw [live a ha.1 ha.2 h, live a ha.1 ha.2 h]
      exact lineCoefficient_sign X μ (residual X) (axis a ha.2) a QG.Scalar.Binding.radius.b (floor n)
        ha.2.1 ha.2.2 hrev (QG.Scalar.Binding.OccupiedResidualSplit.sign X)
        (orderedRead_sign (.marked T) μ hrev hpos entries a ha.2) _ _
        (fieldSign X μ (jointAt a.dyad ha.1) h.opposite hrev h.scalar a.positive v)
    · rw [emptyRead a ha, emptyRead a ha]
      exact (sign_zero (x := X)).symm
  mate a v := by
    by_cases ha : Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let h := H a.dyad ha.1
      rw [live a.mate ha.1 ha.2 h, live a ha.1 ha.2 h]
      exact lineCoefficient_mate X μ (residual X) a QG.Scalar.Binding.radius.b
        (axis a ha.2) (axis a.mate ha.2) (QG.Scalar.Binding.OccupiedResidualSplit.mate X)
        (orderedRead_mate (.marked T) μ hrev hpos entries a ha.2)
        (floor n) ha.2.1 ha.2.2 (digits_pos a.scaleIndex) _ _
        (fieldOpposite X μ (jointAt a.dyad ha.1) h.opposite a.positive v)
    · rw [emptyRead a.mate ha, emptyRead a ha]
      exact (mate_zero (x := X) (a := a) (first := floor n) (digits_pos a.scaleIndex)).symm
  rotation L hL a v := by
    by_cases ha : Z.s.floor ≤ a.dyad ∧ floor n ≤ a.scaleIndex ∧ a.band.Nonempty
    · let h := H a.dyad ha.1
      refine rotate_congr (x := X) L hL (live a ha.1 ha.2 h ((X).F.boost L v))
        (live a ha.1 ha.2 h v) ?_
      exact lineCoefficient_rotate X μ (residual X) (axis a ha.2) a QG.Scalar.Binding.radius.b (floor n)
        ha.2.1 ha.2.2 L hL (QG.Scalar.Binding.OccupiedResidualSplit.rotate X L hL)
        (orderedRead_rotate (.marked T) μ hrev hpos entries a ha.2 L hL) _ _
        (fieldRotate X μ (jointAt a.dyad ha.1) h.opposite h.rotation a.positive L hL v)
    · refine rotate_congr (x := X) L hL (emptyRead a ha ((X).F.boost L v)) (emptyRead a ha v) ?_
      change curry X (0 : State a c (floor n) (digits a.scaleIndex)) =
        QG.Scalar.Binding.MovingAttachmentRotation.sectionRotate X a L hL (digits a.scaleIndex)
          (curry X (0 : State a c (floor n) (digits a.scaleIndex)))
      simp only [map_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
