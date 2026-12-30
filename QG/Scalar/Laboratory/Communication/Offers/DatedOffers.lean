import QG.Scalar.Laboratory.Communication.Offers.DatedRun
import QG.Scalar.Laboratory.Communication.Offers.PilotOfferRows
import QG.Scalar.Laboratory.Communication.Offers.OpeningVacant

/-! Dated flag columns on the actual guarded offers. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Program cell offer branch)
open PresetTable (means)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n j : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {z : Check} {direct : Bool} {ρ : State x.H} {t δ : ℝ}

local notation "S" => physicalS j

theorem main_flags (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hd : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    ∀ a ∈ Icc t (4*S), DatedBranches E.D j (means E install (.inl s)) R.J R.G
      (install s) t a δ s.accept (E.compared install s t).write (branch (E.opening install s t)) := by
  obtain ⟨hDate, hEnd⟩ := main_offer_dates s E.hS E.hn ht
  have h : t ∈ Icc (-S) (4*S) := ⟨hDate.1, hDate.2.trans hEnd⟩
  exact R.main (E.compared install s t) h
    (PresetTable.main_opening_vacant E install s R.C R.derivative R.initial hd ht)
    (E.compared_pilotOffer install s ht) (E.main_mem install h s)

theorem trial_flags (R : DatedRun E E.D install (.inr z) ρ δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hPilot : PilotOffer E.D (means E install (.inr z)) S t z.site.accept
      o.compared.write o.compared.row)
    (hRows : ∀ l f, o.compared.row l f ∈ E.ordinaryRows) :
    ∀ a ∈ Icc t (4*S), DatedBranches E.D j (means E install (.inr z)) R.J R.G
      ρ t a δ z.site.accept o.compared.write (freshBranch o.fresh) := by
  obtain ⟨hDate, hEnd⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have h : t ∈ Icc (-S) (4*S) := ⟨hDate.1, hDate.2.trans hEnd⟩
  exact R.trial o.compared h
    (PresetTable.trial_opening_vacant E install z R.C R.derivative R.initial direct hLocal hAlt ht)
    hPilot hRows

end QG.Scalar.Measurements.Laboratory.DatedRun
