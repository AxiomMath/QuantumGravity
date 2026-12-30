import QG.Scalar.Laboratory.Communication.Offers.PressedRelay
import QG.Scalar.Laboratory.Communication.Offers.OfferDates

/-! The station intervals lie inside the dated comparison slab. -/

namespace QG.Scalar.Measurements.Laboratory

open Set ScalarModel.Lab
open private opening_before_first relay_windows_order start_le_end slotStart slotEnd
  from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar

set_option autoImplicit false

theorem relayLinkInterval_subset_dated {s : Program} {S t : ℝ} {n r : ℕ}
    (hLong : s.trial = .long) (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) (hr : r ∈ Finset.range (n + 1)) :
    relayLinkInterval s S n t r ⊆ Icc t (4 * S) := by
  intro a ha
  have hStart := (opening_before_first hLong hS hn ht).2
  have hLo : t ≤ longRelayCut s S n t r := by
    by_cases he : r = 0
    · simp [longRelayCut, he]
    rw [longRelayCut, ite_eq_right he]
    have hWidth := (QG.Scalar.Laboratory.relay_interior s hS hn (show 1 ≤ r by omega)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).1
    by_cases hOne : r = 1
    · simpa only [hOne] using hStart.trans (start_le_end (by simpa only [hOne] using hWidth.le))
    · exact hStart.trans ((start_le_end (QG.Scalar.Laboratory.relay_interior s hS hn le_rfl (by omega)).1.le).trans
        ((relay_windows_order s hS hn (show 1 < r by omega)).le.trans (start_le_end hWidth.le)))
  have hEnd := (main_offer_dates s hS hn ht).2
  have hWindow : 0 ≤ window S n := by
    unfold window cell
    exact div_nonneg (div_nonneg (link_bounds hS hn).1.le (by norm_num)) (by norm_num)
  exact ⟨hLo.trans ha.1, (ha.2.trans (min_le_right ..)).trans
    ((le_add_of_nonneg_right hWindow).trans hEnd)⟩

end QG.Scalar.Measurements.Laboratory
