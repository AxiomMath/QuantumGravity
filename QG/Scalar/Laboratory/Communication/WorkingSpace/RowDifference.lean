import QG.Scalar.Laboratory.Communication.WorkingSpace.RowOrders

/-! A norm comparison against the original ordinary graph on a
common input. The same bound also compares two physical rows
before and after the supply cut. -/

noncomputable section
namespace QG.Scalar.Measurements.Laboratory
open ScalarModel

def RowDifference {H : Hilbert} (E : Spectrum H) (U : Unitary H H)
    (n : ℕ) (C : ℝ) (R Q : Op H) : Prop :=
  ∀ ⦃v : H.E⦄ ⦃b : ℝ⦄, E.graphBound n v b → ‖R (U v) - U (Q v)‖ ≤ C * b

end QG.Scalar.Measurements.Laboratory
