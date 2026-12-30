import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingFactor

/-! The chosen cell charts, enclosure and vacancy separation on an
arbitrary final registration of the same elementary carrier. -/

noncomputable section

namespace QG.Scalar.Binding.PhysicalBindingFactor

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open BindingReserveInputs (Data)

variable {c : Constants} {j : ℕ} {C τ : ℝ}
variable (D : Data (elementaryInputs c).witness radiusCalibration j C τ)
variable {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c))
  (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o

/-- Retain the original supply. Both charts use the same Fock waves. -/
def rows : Data x₀ radiusCalibration j C τ where
  supply := D.supply
  charts := D.charts
  enclosure := D.enclosure
  rowVacancyApart := fun m hm copy U _ hv I V _ hw =>
    D.rowVacancyApart m hm copy U hv (I := I) ⟨V.five, V.six⟩ hw

theorem same_moving : (rows D F plan o).fixed.moving = D.fixed.moving := by rfl

theorem same_fixed : (rows D F plan o).fixed.fixed = D.fixed.fixed := by
  exact congrArg (FixedRowProjections.aggregateFixed radiusCalibration x₀
    (GlobalTableSpectrum.floor j)) (same_moving D F plan o)

end QG.Scalar.Binding.PhysicalBindingFactor
