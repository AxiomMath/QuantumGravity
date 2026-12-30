import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn

/-! Differences at the two signed displacements of a moving strength. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The step is L^(-k), with k fixed before the estimates. -/
def ResponseSteps {X : Type*} [NormedAddCommGroup X] (s : ResponseScale) (k : ℕ)
    (u v w : ℕ → X) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    let a := ((s.L n)^k)⁻¹ * s.R n
    ‖v n - u n‖ ≤ s.L n^ε * a ∧ ‖w n - u n‖ ≤ s.L n^ε * a ∧
      ‖(v n - u n) + (w n - u n)‖ ≤ s.L n^ε * a^2

end QG.Scalar.Fields
