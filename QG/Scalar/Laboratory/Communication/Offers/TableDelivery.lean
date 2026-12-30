import QG.Canonical.Timing
import QG.Scalar.Laboratory.Communication.Offers.RunningTable
import QG.Scalar.Laboratory.Communication.Offers.MainPayment
import QG.Scalar.Laboratory.Communication.Offers.DatedLinks
import QG.Scalar.Laboratory.Communication.Offers.MainPassage
import QG.Scalar.Laboratory.Communication.Offers.MainTests

/-! The delivery clauses on the same running table and guarded openings. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.RunningTable

open ScalarModel ScalarModel.Lab
open StageTemplates (library)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n d q steps : ℕ} {C δ : ℝ}
  {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {Z : Aperture w j d}

/-- The main run supplies the debit, link and terminal tests, with the
clock bins and stamp law on its actual guarded output. -/
theorem delivery_of_runs (T : RunningTable E U q Z steps) (hBounds : RunBounds j n δ)
    (hRuns : Canonical.Timing.runs library T.apparatus j n q C δ T.shots) :
    Canonical.Timing.Delivery library T.apparatus j n q C δ T.shots := by
  refine ⟨⟨E.addressed T.install, E.installed T.install⟩, E.presets T.install, hRuns, ?_⟩
  intro s t ht
  let P := T.run (.inl s)
  obtain ⟨_, hBins, hPrint⟩ := P.dated.main_passage_readout hBounds.div ht hBounds.tail
    P.pulse hBounds.width hBounds.nonneg hBounds.unit
  exact ⟨P.main_payment hBounds t ht, P.dated.main_linkChecks hBounds.div ht hBounds.nonneg,
    hBins, hPrint, fun k => ⟨P.dated.main_terminalTest hBounds.div ht hBounds.nonneg k,
      fun hs => hBounds.long s hs k⟩⟩

end QG.Scalar.Measurements.Laboratory.RunningTable
