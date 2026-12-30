import QG.Scalar.Integration.ClockLines.RegisteredMarkedLine

/-! Decide the original line map and its support before extending
the eight physical factors. Registering the chosen clock then
recovers both the whole head and the coefficient read. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation QG.Scalar.Binding
open Canonical.MovingProduct (Cell)
open OccupiedSynthesis (E)
open MovingOldAnalysis (lineProjection)

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- The signed open interval of the chosen clock, on the original
joined line. This is `MovingOldAnalysis.lineProjection` at registration. -/
def markedInterval (Z : RegisteredClockBlocks) (a : Cell) : Op (Z.H a.dyad) :=
  (Z.join a.dyad).right.pull (Z.line.X.P
    ((fun u => (if a.positive then 1 else -1) * clockSpeed Z.s a.dyad * u) ''
      Set.Ioo (4 * r a.dyad * Z.s.h a.dyad) ((r a.dyad) ^ 4)))

variable {c : Constants} {n : ℕ} {τ lo hi : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c))
    (T : PrivateBinding.Table S n)
    (G : ∀ a : Cell, Between (Z.H a.dyad) (E c n a))
    (hZ : ∀ (j : ℕ) (u : (Z.H j).E) (s : Finset Cell),
      ∑ a ∈ s, ‖if ha : a.dyad = j then
        G a (cast (congrArg (fun k => (Z.H k).E) ha.symm) u) else 0‖ ^ 2 ≤ ‖u‖ ^ 2)
    (hActions : OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n)
      (Z.markedRead V T G))
    (H : Z.Shell V lo hi)
    (hFixed : ∀ {v : completedHilbert.E}, OccupiedHard.HardFraction (elementaryInputs c).witness (1/20) v →
      (OccupiedReserve.marked T).fixed.fixed v = 0)

/-- A single equality of clocks suffices after both factor selections.
The coefficients in every cell, including the inactive ones, are read
from the original map transported along that equality. -/
theorem markedReadback
    (line : ∀ a v, G a (Z.markedInterval a v) = G a v)
    {axes : WeightedAxes} {m : ℕ → ℕ} {J : ℝ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (installed : Z = ofClock F p o d) :
    let O := Z.markedFromLine V T G hZ hActions H (@hFixed)
    O.Q = (ofClock F p o d).Q V.map ∧
      ∃ G' : ∀ a : Cell, Between (d.H a.dyad) (E c n a),
        (∀ a v, G' a (lineProjection d a v) = G' a v) ∧
          O.analyse = (ofClock F p o d).markedRead V T G' := by
  subst Z
  exact ⟨rfl, G, line, rfl⟩

end QG.Scalar.Integration.RegisteredClockBlocks
