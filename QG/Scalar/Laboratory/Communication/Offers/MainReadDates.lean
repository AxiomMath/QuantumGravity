import QG.Scalar.Laboratory.Communication.Offers.MainLanding
import QG.Scalar.Laboratory.Communication.Offers.OfferDates

/-! Every full main terminal window lies in the post-offer portion of the drive slab. -/

namespace QG.Scalar.Measurements.Laboratory

open Set ScalarModel.Lab
open private opening_span from QG.Scalar.Laboratory.Communication.Offers.MainLanding

set_option autoImplicit false

theorem main_read_date_mem_Icc (s : Program) {S t a : ℝ} {n : ℕ} (k : Use)
    (hS : 0 < S) (hn : 4 ≤ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (ha : |a - terminal s S n k| ≤ window S n) : a ∈ Icc t (4 * S) := by
  have hCell : 0 ≤ cell S n := by unfold cell link; positivity
  have hOrder : terminal s S n .entry ≤ terminal s S n k ∧
      terminal s S n k ≤ terminal s S n .second := by
    cases k <;> simp only [terminal] <;> constructor <;> linarith
  have hStart := (opening_span s hS hn ht).2
  have hEnd := (main_offer_dates s hS hn ht).2
  obtain ⟨hLower, hUpper⟩ := abs_le.mp ha
  exact ⟨by linarith only [hStart, hOrder.1, hLower], by linarith only [hEnd, hOrder.2, hUpper]⟩

end QG.Scalar.Measurements.Laboratory
