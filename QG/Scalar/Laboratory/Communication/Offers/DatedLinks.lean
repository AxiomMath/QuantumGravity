import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.LinkDates
import QG.Scalar.Laboratory.Communication.Offers.RelayColumns

/-! Link checks at every original station date of the dated main run. -/

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {t δ : ℝ}

theorem main_linkChecks (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hδ : 0 ≤ δ) : LinkChecks (E.apparatus install) s (physicalS j) n t δ := by
  apply E.linkChecks_of_dated_columns install s t δ
  intro hLong hAccept r hr
  dsimp only
  intro a ha
  have hDate := relayLinkInterval_subset_dated hLong E.hS E.hn ht hr ha
  exact E.relayColumns_of_datedBranches install R.C R.drive R.derivative R.gauge
    hDiv hδ hLong hAccept ht hr ha (R.main_flags hDiv ht a hDate)

end QG.Scalar.Measurements.Laboratory.DatedRun
