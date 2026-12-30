import QG.Scalar.Integration.ClockLines.RegisteredMarkedLine
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

/-! Covariance of the original coefficient read before binding and placement. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.OccupiedSynthesis (E)
open private momentum_factors from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (Z : RegisteredClockBlocks)
    (G : ∀ a : Cell, Between (Z.H a.dyad) (E c n a))

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- Read the original coefficient space through the adjoint clock-block put. -/
def rawLineRead (a : Cell) : Between completedHilbert (E c n a) :=
  (G a).comp (Z.put a.dyad).toContinuousLinearMap.adjoint

/-- Raw covariance supplies the four marked read actions for any binding
table and placement. -/
theorem markedRead_covariance
    (hRaw : QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := X) (n := n) (Z.rawLineRead G))
    (V : FactorMap (elementaryBoundary c)) (T : QG.Scalar.Binding.PrivateBinding.Table S n) :
    QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := X) (n := n) (Z.markedRead V T G) := by
  let binding := QG.Scalar.Binding.PrivateBinding.bind T
  let F := binding.trans V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU a v
    have hV := momentum_factors (x := X) U hU V.map V.symmetry
    have hB := momentum_factors (x := X) U hU binding.map binding.symmetry
    have hF : Function.Commute F.map ((X).F.charge.P (Prod.snd ⁻¹' U)) := hV.comp_left hB
    exact (congrArg (Z.rawLineRead G a) (hF v)).trans (hRaw.momentum U hU a (F.map v))
  · intro a v
    exact (congrArg (Z.rawLineRead G a) (F.symmetry.2.1 v)).trans (hRaw.scalar a (F.map v))
  · intro a v
    exact (congrArg (Z.rawLineRead G a.mate) (F.symmetry.2.2.1 v)).trans (hRaw.mate a (F.map v))
  · intro L hL a v
    exact (congrArg (fun w => QG.Scalar.Binding.MovingCellSections.curry X (Z.rawLineRead G a w))
      (F.symmetry.2.2.2.2 L hL v)).trans (hRaw.rotation L hL a (F.map v))

end QG.Scalar.Integration.RegisteredClockBlocks
