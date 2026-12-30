import QG.ScalarModel.BlackHoles.ClockScale
import QG.Boson.Completion
import QG.Spectral.Continuous
import QG.Recognition.TimeAverage

/-! The age-dependent read on the original and added line summands. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Undo the two physical phases on the unplaced rows and include the
square root of the line speed. -/
def lineUnwind (s : Schedule) (j : ℕ) (C : Spectrum completedHilbert)
    (R D : completedHilbert.E →L[ℂ] E) (u : completedHilbert.E) (t : ℝ) : E :=
  Real.sqrt (clockSpeed s j) •
    (R (C.bounded (forward 1 (-t)) u) + forward 1 (-t) (r j) • D u)

theorem lineUnwind_continuous (s : Schedule) (j : ℕ) (C : Spectrum completedHilbert)
    (R D : completedHilbert.E →L[ℂ] E) (u : completedHilbert.E) :
    Continuous (lineUnwind s j C R D u) := by
  have hOrbit : Continuous (fun t : ℝ => C.bounded (forward 1 (-t)) u) :=
    QG.Spectral.continuousBoundedOrbit C u (f := fun t : ℝ => forward 1 (-t))
      (by unfold Function.uncurry forward; fun_prop) zero_le_one
      (fun t e => (forwardNorm 1 (-t) e).le)
  have hPhase : Continuous (fun t : ℝ => forward 1 (-t) (r j)) := by
    unfold forward
    fun_prop
  exact continuous_const.smul ((R.continuous.comp hOrbit).add (hPhase.smul continuous_const))

end QG.Scalar.Integration.RegisteredClockBlocks
