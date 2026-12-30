import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.DatedTrialChecks
import QG.Scalar.Laboratory.Communication.Offers.TrialReadDates
import QG.Scalar.Laboratory.Communication.Offers.TrialReaders
import QG.Scalar.Laboratory.Communication.Offers.TrialReadWord

/-! The standby fresh offer satisfies the original entry read clause. -/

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

theorem standbyChecks (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (hz : z.port = .standby) (direct : Bool)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ) :
    ∀ k : Use, k = .entry → ∀ a, |a - z.whenRead S n k| ≤ window S n / 2 →
      ∃ B : Channel x.H (Register Report),
        Terminal (App).modes ((App).station 1) ((App).write z.site) true B ∧
        Accessible (supportedLabels x
          (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull ∧
        (E.standbyOffer install z direct ρ t).fresh.checked z.site.accept (0, 0) B oneWord
          (a - t) δ allowed := by
  intro k hk a ha
  subst k
  have hWindow := trialRead_full_window E.hS E.hn ha
  have hDate := trialRead_standby_mem hz E.hS E.hn ht hWindow
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  obtain ⟨hOffer, hEnd⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hRows := E.standby_mem install ⟨hOffer.1, hOffer.2.trans hEnd⟩ z direct ρ
  let o := E.standbyOffer install z direct ρ t
  have hBranches := R.trial_flags o hLocal hAlt ht
    (E.standbyOffer_pilotOffer install z direct ρ hAlt ht) hRows a hDate
  obtain ⟨B, hRead, hAccess⟩ := E.standbyReader_exists install z hz
  refine ⟨B, hRead, hAccess, o.pressed_checked_of_datedBranches install R.C R.drive
    R.derivative R.gauge hδ (StageLayout.station_live _) (pilot_off_rail _) B oneWord allowed ?_ hBranches⟩
  dsimp only
  intro l r b d hb hd u v Q
  exact trialRead_standby hz hLocal R.C E.hS E.hn direct ht hWindow R.derivative R.initial
    R.gauge hRead l r b d hb.1 hd.1 u v Q

end QG.Scalar.Measurements.Laboratory.DatedRun
