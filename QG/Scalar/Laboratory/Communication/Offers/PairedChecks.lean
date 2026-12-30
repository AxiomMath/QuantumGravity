import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.DatedTrialChecks
import QG.Scalar.Laboratory.Communication.Offers.TrialReadDates
import QG.Scalar.Laboratory.Communication.Offers.TrialReaders
import QG.Scalar.Laboratory.Communication.Offers.TrialReadPaired

/-! The paired fresh offer satisfies all three original read windows. -/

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

theorem pairedChecks (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (hz : z.port = .paired) (direct : Bool)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ) :
    ∀ k : Use, True → ∀ a, |a - z.whenRead S n k| ≤ window S n / 2 →
      ∃ B : Channel x.H (Register Report),
        (if z.site.coherent ∨ k = .entry then
          Terminal (App).modes ((App).rails z.site k) ((App).write z.site) true B
          else records (App).modes ((App).write z.site) B) ∧
        Accessible (supportedLabels x
          (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull ∧
        (E.pairedOffer install z direct ρ t).fresh.checked z.site.accept (0, 0) B
          (wanted z.site z.second k) (a - t) δ allowed := by
  intro k _ a ha
  have hWindow := trialRead_full_window E.hS E.hn ha
  have hDate := trialRead_paired_mem hz E.hS E.hn ht hWindow
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  obtain ⟨hOffer, hEnd⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hRows := E.paired_mem install ⟨hOffer.1, hOffer.2.trans hEnd⟩ z direct ρ
  let o := E.pairedOffer install z direct ρ t
  have hBranches := R.trial_flags o hLocal hAlt ht
    (E.pairedOffer_pilotOffer install z direct ρ hAlt ht) hRows a hDate
  have hRails : ∀ i ∈ StageLayout.pilotModes n, i ∉ Set.range (Function.uncurry
      (trialPairedSource n z direct)) := by
    cases direct <;> exact pilot_off_rail _
  obtain ⟨B, hRead, hAccess⟩ := E.pairedReader_exists install z hz k
  refine ⟨B, hRead, hAccess, o.pressed_checked_of_datedBranches install R.C R.drive
    R.derivative R.gauge hδ (trialPairedSource_live n z direct) hRails B
    (wanted z.site z.second k) allowed ?_ hBranches⟩
  dsimp only
  intro l r b d hb hd u v Q
  exact trialRead_paired hz R.C E.hS E.hn direct ht hWindow R.derivative R.initial R.gauge hRead
    l r b d hb.1 hd.1 hd.2 u v Q

end QG.Scalar.Measurements.Laboratory.DatedRun
