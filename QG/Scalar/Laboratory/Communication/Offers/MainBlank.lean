import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.PilotCoverage
import QG.Scalar.Laboratory.Communication.Offers.BlankChecks

/-! The vacancy cost of the main opening on its actual guarded stock. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {t δ : ℝ}

local notation "S" => physicalS j

/-- At the actual guarded opening, the origin rails jointly pass the
vacancy test with probability at least one minus half the budget. -/
theorem main_blank (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ P, E.modes.check {a | ∀ i k, a (StageLayout.origin s i k) = 0} P ∧
      1 - probability (E.opening install s t).supply.stock P ≤ δ / 2 := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  have hSlab : t ∈ Icc (-S) (4 * S) := ⟨hDate.1, hDate.2.trans hStop⟩
  have hFix : ∀ u ∈ range (E.D.V 0), R.G (t / S) u = u := by
    rintro _ ⟨v, rfl⟩
    exact PresetTable.main_opening_vacant E install s R.C R.derivative R.initial hDiv ht v
  obtain ⟨v, hZero, hError⟩ := PresetTable.blank_columns_of_datedBefore (R.before t hSlab) hFix
  refine E.mainBlank_of_gauged_columns E.D R.gauge install s t v hδ hZero ?_
  simpa only [centreColumnError, E.stock_columns install rfl s t] using
    hError.trans (ENNReal.ofReal_le_ofReal hBudget)

end QG.Scalar.Measurements.Laboratory.DatedRun
