import QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeCharge
import QG.Scalar.Laboratory.Communication.Offers.MainDebit

/-! The literal main programme bill from the signed charge record. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open ScalarModel.Lab (Program cell installedStock offer timing)
open Canonical.Timing (StockBand)
open private comparedOnOrdinary_row from QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}

/-- The opening stock and every billed field are the actual reduced
presentations of the same guarded programme. -/
theorem Equipment.programDebit_of_charge (E : Equipment w (physicalS j) n)
    (U : StockBand E.modes j ε) (hOrd : U.D = E.D) (install : Program → State x.H)
    (s : Program) {t δ : ℝ}
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hScale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ))
    (hStock : installedStock x j (install s) δ)
    (hBlank : ∃ P, E.modes.check {a | ∀ i k, a (StageLayout.origin s i k) = 0} P ∧
      1 - probability (E.opening install s t).supply.stock P ≤ δ/2)
    (hTiming : timing (E.grid install s) s (physicalS j) δ ((E.apparatus install).label s)
      ((E.apparatus install).switch s) t (install s) (E.opening install s t))
    (hCharge : ProgrammeCharge U E.ordinaryRows (install s) (δ/4*c.mass)) :
    Canonical.Timing.programDebit (E.apparatus install) s j n δ t := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  have htSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  let M := comparedOnOrdinary hOrd.symm (E.compared install s t)
  have hRows (l : ScalarModel.Lab.Letter) (f : ScalarModel.Lab.Flag) : M.row l f ∈ E.ordinaryRows := by
    dsimp only [M]
    rw [comparedOnOrdinary_row]
    exact E.main_mem install htSlab s l f
  refine E.program_debit install s ht hδ hδ' hScale hStock hBlank hTiming ?_ ?_
  · intro a ha
    exact hCharge.before htSlab.2 ha (E.stock_reduced install s a)
  · intro input _ a ha σ hOut
    exact hCharge.main M hDate hStop hRows ha (E.stock_reduced install s t) hOut

end QG.Scalar.Measurements.Laboratory
