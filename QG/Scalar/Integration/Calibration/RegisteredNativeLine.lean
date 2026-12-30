import QG.Scalar.Integration.ClockLines.RegisteredLineSource
import QG.Scalar.Integration.ClockCoordinates.RegisteredStoppedActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilBlock

/-! The three premises at the occupied installation follow together
from the unplaced sources at the common chart floor. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Choose the chart floor before any of the marked or experimental
data. Use the original clock for the charge and all ordered axes. -/
theorem eventually_native (c : Constants) :
    ∀ᶠ n : ℕ in atTop, ∀ {τ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table S n) (Z : RegisteredClockBlocks), n ≤ Z.s.floor →
    ∀ (μ : Measure Front.Fine) [IsFiniteMeasure μ] (hrev : MeasurePreserving Front.reverse μ μ)
      (hpos : ∀ j, 0 < μ {q | q.1.1 = j}) {N : ℕ → ℕ → ℕ}
      (entries : ∀ j k, Fin (N j k) → Lp completedHilbert.E 2 (μ.prod (volume : Measure ℝ)))
      (P : LineFlights (elementaryInputs c).witness Z.s) (A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j)
      (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (shear : ℝ → ℝ),
    let D := fun j hj => (A j hj).data g hg (shear (r j))
    let rev := fun j hj => (A j hj).reverse
    let line := Z.stoppedLine T μ hrev hpos entries D rev
    (∀ a v, line a (Z.markedInterval a v) = line a v) ∧
    (∀ (j : ℕ) (u : (Z.H j).E) (s : Finset Cell),
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        line a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
    QG.Scalar.Binding.OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n)
      (Z.rawLineRead line) ∧
    (∀ j, Z.s.floor ≤ j → Z.PutActions c j) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (QG.Scalar.Binding.OccupiedRecoilBlock.eventually_chart c)
  filter_upwards [eventually_ge_atTop m] with n hn
  intro τ S T Z late μ finite hrev hpos N entries P A g hg shear D rev line
  refine ⟨Z.stoppedLine_interval T μ hrev hpos entries D rev,
    Z.stoppedLine_budget T μ hrev hpos entries D rev,
    Z.stoppedLine_covariance T μ hrev hpos entries D rev ?_, fun j hj => (A j hj).pairs.putActions hj⟩
  exact fun j hj => (A j hj).stopped g hg (shear (r j)) hrev
    (hm j ((hn.trans late).trans hj))

end QG.Scalar.Integration.RegisteredClockBlocks
