import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.DatedTrialChecks
import QG.Scalar.Laboratory.Communication.Offers.TrialReadDates
import QG.Scalar.Laboratory.Communication.Offers.TrialReaders
import QG.Scalar.Laboratory.Communication.Offers.TrialReadMemory

/-! The memory fresh offer satisfies the original tests of the loaded layer and the second layer. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private pilot_off_rail from QG.Scalar.Laboratory.Communication.Offers.PilotOfferRows

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {ρ : State x.H} {t δ : ℝ}

local notation "S" => physicalS j
local notation "App" => E.apparatus install

theorem memoryChecks (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (last : Bool) (hz : z.port = .memory last)
    (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ) :
    ∀ k : Use, (k = trialLayer last ∨ k = .second) → ∀ a,
      |a - z.whenRead S n k| ≤ window S n / 2 →
      ∃ B : Channel x.H (Register Report),
        Terminal (App).modes ((App).rails z.site k) ((App).write z.site) true B ∧
        Accessible (supportedLabels x
          (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull ∧
        (E.memoryOffer install z last ρ t).fresh.checked z.site.accept (0, 0) B
          (if last ∨ k = .first ∨ z.second then oneWord else blankWord) (a - t) δ allowed := by
  intro k hk a ha
  have hWindow := trialRead_full_window E.hS E.hn ha
  have hDate := trialRead_record_memory_mem (Or.inr hz) E.hS E.hn ht hk hWindow
  obtain ⟨hOffer, hEnd⟩ := trial_offer_dates z true E.hS E.hn hLocal ht
  have hRows := E.memory_mem install ⟨hOffer.1, hOffer.2.trans hEnd⟩ z last ρ
  let o := E.memoryOffer install z last ρ t
  have hBranches := R.trial_flags o hLocal (QG.Scalar.Laboratory.trialDirect_alternative z) ht
    (E.memoryOffer_pilotOffer install z last ρ ht) hRows a hDate
  obtain ⟨B, hRead, hAccess⟩ := E.memoryReader_exists install z last hz k
  refine ⟨B, hRead, hAccess, o.pressed_checked_of_datedBranches install R.C R.drive
    R.derivative R.gauge hδ ((StageLayout.joins z.site).2.1 _) (pilot_off_rail _) B
    (if last ∨ k = .first ∨ z.second then oneWord else blankWord) allowed ?_ hBranches⟩
  dsimp only
  intro l r b d hb hd u v Q
  exact trialRead_memory last hz hLocal R.C E.hS E.hn ht hk hWindow R.derivative R.initial
    R.gauge hRead l r b d hb.1 hd.1 u v Q

end QG.Scalar.Measurements.Laboratory.DatedRun
