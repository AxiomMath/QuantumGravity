import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.DatedTerminal
import QG.Scalar.Laboratory.Communication.Offers.MainReadDates

/-! The dated main run supplies each original terminal test. -/

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.LaboratoryAccess

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {t δ : ℝ}

local notation "S" => physicalS j

theorem main_terminalChecks (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ)
    (k : Use) (a : ℝ) (ha : |a - terminal s S n k| ≤ window S n / 2) :
    ∃ D, TerminalChecks (E.apparatus install) s S n k t a δ D := by
  have hS := E.hS
  have hWindow : 0 ≤ window S n := by unfold window cell link; positivity
  have hRead := ha.trans (half_le_self hWindow)
  have hDate := main_read_date_mem_Icc s k hS E.hn ht hRead
  exact E.mainTerminalChecks_of_datedBranches install R.C R.drive R.derivative R.gauge
    hδ hDiv ht hRead (R.main_flags hDiv ht a hDate)

theorem main_terminalTest (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ)
    (k : Use) (a : ℝ) (ha : |a - terminal s S n k| ≤ window S n / 2) :
    terminalTest (E.apparatus install) s S n k t a δ :=
  R.main_terminalChecks hDiv ht hδ k a ha

end QG.Scalar.Measurements.Laboratory.DatedRun
