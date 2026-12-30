import QG.Scalar.Integration.ClockLines.RegisteredLineAnalysis
import QG.Scalar.Integration.ClockLines.RegisteredLineData
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedEnlargement

/-! The original stopped optical reading on the marked table uses the
two alternating radial copies and the enlarged travelling split. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)
open QG.Scalar.Binding.OccupiedSynthesis (E)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.OccupiedEnlargement (travel)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {c : Constants} {n : ℕ} {τ : ℝ}

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

variable {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ} (T : QG.Scalar.Binding.PrivateBinding.Table S n)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
    (hpos : ∀ j, 0 < μ {q | q.1.1 = j}) {N : ℕ → ℕ → ℕ}
    (entries : ∀ j k, Fin (N j k) → Lp completedHilbert.E 2 (μ.prod (volume : Measure ℝ)))
    (D : ∀ j, Z.s.floor ≤ j → LineData completedHilbert (Z.H j) μ)
    (rev : ∀ j ≥ Z.s.floor, Z.Reverses c j)

local notation "lineAxes" => QG.Scalar.Binding.OccupiedOrdering.ordered (QG.Scalar.Binding.OccupiedReserve.marked T) μ hrev hpos entries

/-- The ordering uses the actual marked reserve, with all of its old
quotient coordinates retained in the pre-attachment space. -/
def stoppedLine : ∀ a : Cell, Between (Z.H a.dyad) (E c n a) :=
  Z.orderedLine X μ (residual X) QG.Scalar.Binding.radius lineAxes
    (fun j hj => (D j hj).transform X Z.s j (residual X) (travel X j).regroup (Z.put j) (rev j hj).place)

theorem stoppedLine_interval (a : Cell) (v : (Z.H a.dyad).E) :
    Z.stoppedLine T μ hrev hpos entries D rev a (Z.markedInterval a v) =
      Z.stoppedLine T μ hrev hpos entries D rev a v :=
  Z.orderedLine_interval X μ (residual X) QG.Scalar.Binding.radius lineAxes
    (fun j hj => (D j hj).transform X Z.s j (residual X) (travel X j).regroup (Z.put j) (rev j hj).place) a v

/-- Both signs, the two parity copies and all frequency bands share
the single original block norm. No installation enters the estimate. -/
theorem stoppedLine_budget (j : ℕ) (u : (Z.H j).E) (s : Finset Cell) :
    ∑ a ∈ s, ‖if ha : a.dyad = j then
        Z.stoppedLine T μ hrev hpos entries D rev a
          (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  Z.orderedLine_budget X μ (residual X) QG.Scalar.Binding.radius lineAxes
    (fun j hj => (D j hj).transform X Z.s j (residual X) (travel X j).regroup (Z.put j) (rev j hj).place)
    (fun j hj => (D j hj).transform_le X Z.s j (residual X) (travel X j).regroup
      (Z.put j) (rev j hj).place) j u s

end QG.Scalar.Integration.RegisteredClockBlocks
