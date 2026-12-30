import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.DatedTrialChecks
import QG.Scalar.Laboratory.Communication.Offers.TrialReadDates
import QG.Scalar.Laboratory.Communication.Offers.TrialReaders
import QG.Scalar.Laboratory.Communication.Offers.TrialReadRecord

/-! The record fresh offer satisfies the original read clauses with the ready input included. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private writer_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {ρ : State x.H} {t δ : ℝ}

local notation "S" => physicalS j
local notation "App" => E.apparatus install

theorem recordChecks (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (last : Bool) (hz : z.port = .record last)
    (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n) (hδ : 0 ≤ δ) :
    ∀ k : Use, (k = trialLayer last ∨ k = .second) → ∀ a,
      |a - z.whenRead S n k| ≤ window S n / 2 →
      ∃ B : Channel x.H (Register Report), records (App).modes ((App).write z.site) B ∧
        Accessible (supportedLabels x
          (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) B.pull ∧
        (E.recordOffer install z last ρ t).fresh.checked z.site.accept none B
          (fromRecord last (z.second && k == .second)) (a - t) δ Set.univ := by
  intro k hk a ha
  have hWindow := trialRead_full_window E.hS E.hn ha
  have hDate := trialRead_record_memory_mem (Or.inl hz) E.hS E.hn ht hk hWindow
  obtain ⟨hOffer, hEnd⟩ := trial_offer_dates z true E.hS E.hn hLocal ht
  have hRows := E.record_mem install ⟨hOffer.1, hOffer.2.trans hEnd⟩ z last ρ
  let o := E.recordOffer install z last ρ t
  have hBranches := R.trial_flags o hLocal (QG.Scalar.Laboratory.trialDirect_alternative z) ht
    (E.recordOffer_pilotOffer install z last ρ ht) hRows a hDate
  have hWriter : Function.Injective (Function.uncurry ((App).write z.site last)) :=
    fun p q h => congrArg Prod.snd
      (StageLayout.writers_injective (z.site.trial == .sender) (a₁ := (last, p)) (a₂ := (last, q)) h)
  have hRecords : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses ((App).write z.site) last := by
    intro i hi
    rintro ⟨⟨b, k⟩, rfl⟩
    exact writer_not_pilot (z.site.trial == .sender) last b k hi
  obtain ⟨B, hRead, hAccess⟩ := E.recordReader_exists install z last hz
  refine ⟨B, hRead, hAccess, o.record_checked_of_datedBranches install R.C R.drive
    R.derivative R.gauge hδ hWriter hRecords B (fromRecord last (z.second && k == .second))
    Set.univ ?_ hBranches⟩
  dsimp only
  intro l r b d hb hd u v Q
  exact trialRead_record last hz hLocal R.C E.hS E.hn ht hk hWindow R.derivative R.initial
    R.gauge hRead hWriter l r b d hb.2 hd.2 u v Q

end QG.Scalar.Measurements.Laboratory.DatedRun
