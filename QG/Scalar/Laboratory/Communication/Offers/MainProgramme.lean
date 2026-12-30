import QG.Scalar.Laboratory.Communication.Offers.RunningPreset
import QG.Scalar.Laboratory.Communication.Offers.RunBounds
import QG.Scalar.Laboratory.Communication.Offers.MainPassage
import QG.Scalar.Laboratory.Communication.Offers.OfferMonitor

/-! The guarded programme clauses on the installed main grid and its original trajectory. -/

namespace QG.Scalar.Measurements.Laboratory.RunningPreset

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q steps : ℕ} {δ : ℝ}
  {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {F : Canonical.Spares.Frame U.D m} {physical : Canonical.InstalledSupply.Frame U F q}
  {Z : Aperture w j d} {install : Program → State x.H} {σ : State x.H} {s : Program}

local notation "S" => physicalS j
local notation "T" => E.apparatus install

theorem main_programme (P : RunningPreset E U physical Z steps install σ (.inl s) (install s))
    (hBounds : RunBounds j n δ) (t : ℝ) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    let o := (T).openAt s t
    o.input = (Lab.wiring T S n).origin s ∧
      o.supply.localAt o.split (supportedLabels x
        (Metric.ball (c.length • sourcePoint s S n) (c.length * cell S n))) ∧
      timing (E.grid install s) s S δ ((T).label s) ((T).switch s) t ((T).install s) o ∧
      checkedHistory Z s n t (perCut n steps δ) ((T).install s) o ∧
      Canonical.Timing.before U q t ((T).install s) P.τ ∧
      Passage T s S n δ P.R.C.Δ t ∧
      ∃ M : Compared U.D o (E.grid install s).source n S ((T).label s) t,
        Canonical.Timing.operated U q (terminal s S n .second + window S n) ((T).install s) P.τ M ∧
        follows U P.H s P.τ σ M := by
  have hPass := (P.dated.main_passage_readout hBounds.div ht hBounds.tail P.pulse
    hBounds.width hBounds.nonneg hBounds.unit).1
  obtain ⟨_, V, hV, hMonitor⟩ := P.monitor
  have hHistory := E.main_checkedHistory_of_flightMonitor U P.installed Z V hV install s ht P.costs hMonitor
  obtain ⟨hBefore, hOperated, hFollows⟩ :=
    E.main_operated U P.installed P.triangle P.position P.H P.τ σ install s ht P.costs P.centre
  exact ⟨rfl, E.localAt install s t ht, P.dated.main_timing hBounds.div ht hBounds.tail,
    hHistory, hBefore, hPass, _, hOperated, hFollows⟩

end QG.Scalar.Measurements.Laboratory.RunningPreset
