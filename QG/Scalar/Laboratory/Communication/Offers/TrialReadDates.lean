import QG.Scalar.Laboratory.Communication.Offers.TrialTerminalWindows

/-! The port-test windows lie on the active slab after their own guarded offers. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private link_bounds from QG.Scalar.Laboratory.Controls.Calendar
open private trial_read_active from QG.Scalar.Laboratory.Communication.Offers.TrialLanding
open private record_memory_read_after_offer from QG.Scalar.Laboratory.Communication.Offers.TrialTerminalWindows

set_option autoImplicit false

variable {S t a : ℝ} {n : ℕ} {z : Check} {direct : Bool} {k : Use}

theorem trialRead_full_window (hS : 0 < S) (hn : 4 ≤ n)
    (ha : |a - z.whenRead S n k| ≤ window S n / 2) :
    |a - z.whenRead S n k| ≤ window S n := by
  have hLink := (link_bounds hS hn).1
  have hWindow : 0 ≤ window S n := by unfold window cell; positivity
  exact ha.trans (half_le_self hWindow)

private theorem trialRead_le_activeEnd (hS : 0 < S) (hn : 4 ≤ n)
    (ha : |a - z.whenRead S n k| ≤ window S n) : a ≤ 4 * S :=
  (div_le_iff₀ hS).mp (trial_read_active z hS hn ha).2

theorem trialRead_standby_mem (hz : z.port = .standby) (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (ha : |a - z.whenRead S n .entry| ≤ window S n) : a ∈ Icc t (4 * S) := by
  refine ⟨?_, trialRead_le_activeEnd hS hn ha⟩
  have hLink := (link_bounds hS hn).1
  have htU := (abs_le.mp ht).2
  have haL := (abs_le.mp ha).1
  cases direct <;> simp [Check.whenOffered, Check.whenRead, hz, window, cell] at htU haL <;> linarith

theorem trialRead_paired_mem (hz : z.port = .paired) (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (ha : |a - z.whenRead S n k| ≤ window S n) : a ∈ Icc t (4 * S) := by
  refine ⟨?_, trialRead_le_activeEnd hS hn ha⟩
  have hLink := (link_bounds hS hn).1
  have htU := (abs_le.mp ht).2
  have haL := (abs_le.mp ha).1
  cases direct <;> cases k <;>
    simp [Check.whenOffered, Check.whenRead, hz, terminal, window, cell] at htU haL <;> linarith

theorem trialRead_record_memory_mem {last : Bool}
    (hz : z.port = .record last ∨ z.port = .memory last) (hS : 0 < S) (hn : 4 ≤ n)
    (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    (hk : k = (if last then .second else .first) ∨ k = .second)
    (ha : |a - z.whenRead S n k| ≤ window S n) : a ∈ Icc t (4 * S) :=
  ⟨record_memory_read_after_offer hz hS hn ht hk ha, trialRead_le_activeEnd hS hn ha⟩

end QG.Scalar.Measurements.Laboratory
