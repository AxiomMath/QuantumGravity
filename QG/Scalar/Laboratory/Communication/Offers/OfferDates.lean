import QG.Scalar.Laboratory.Communication.Offers.PassageMeshes
import QG.Scalar.Laboratory.Controls.LabReachedComparison

/-! The realized guarded offers and their complete terminal read
windows lie in the physical drive slab. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel.Lab Canonical.Timing
open private main_stop_bounds trial_stop_bounds from QG.Scalar.Laboratory.Communication.Offers.PassageMeshes
open private lab_terminal_second_le from QG.Scalar.Laboratory.Controls.LabReachedComparison
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

set_option autoImplicit false

variable {S t : ℝ} {n : ℕ}

private theorem offer_window_nonneg (hS : 0 < S) (hn : 4 ≤ n) : 0 ≤ window S n := by
  unfold window cell
  exact div_nonneg (div_nonneg (link_bounds hS hn).1.le (by norm_num)) (by norm_num)

theorem main_offer_dates (s : Program) (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    t ∈ Set.Icc (-S) (terminal s S n .second + window S n) ∧
      terminal s S n .second + window S n ≤ 4 * S := by
  obtain ⟨hStart, hOffer, _⟩ := main_stop_bounds s hS hn ht
  exact ⟨⟨hStart, hOffer.trans (le_add_of_nonneg_right (offer_window_nonneg hS hn))⟩,
    lab_terminal_second_le s hS hn⟩

theorem trial_offer_dates (z : Check) (direct : Bool) (hS : 0 < S) (hn : 4 ≤ n)
    (_hLocal : z.local) (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) :
    t ∈ Set.Icc (-S) (z.whenRead S n .second + window S n) ∧
      z.whenRead S n .second + window S n ≤ 4 * S := by
  obtain ⟨hStart, hOffer, _⟩ := trial_stop_bounds z direct hS hn ht
  refine ⟨⟨hStart, hOffer.trans (le_add_of_nonneg_right (offer_window_nonneg hS hn))⟩, ?_⟩
  by_cases hz : z.port = .standby
  · simp only [Check.whenRead, hz, ite_true, window, cell]
    linarith [(link_bounds hS hn).2]
  · simpa only [Check.whenRead, hz, ite_false] using lab_terminal_second_le z.site hS hn

end QG.Scalar.Measurements.Laboratory
