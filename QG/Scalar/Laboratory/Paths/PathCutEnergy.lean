import QG.Scalar.Integration.Placement.RelativeOrders

/-! Shifted energy graphs needed by the physical path experiment. -/

namespace QG.Scalar.Laboratory

open ScalarModel

variable {c : Constants}

/-- Transfer of one free power through the actual identification. -/
def PathForward (x : Realized c) (s : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ v y, Graph (x.F.energy.power s) v y →
    x.D.energy.graphBound s (x.J v) (C * ‖y‖)

/-- At the exit the shifted first graph already pays the free form.
This is used both on the wait difference and on a low physical cut. -/
def PathFirstInverse (x : Realized c) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ v y, Graph (x.D.energy.power 1) v y →
    x.F.energy.graphBound (1/2) (x.J.symm v) (K * ‖y‖)

end QG.Scalar.Laboratory
