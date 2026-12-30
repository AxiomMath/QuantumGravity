import QG.Scalar.Laboratory.Communication.Offers.RunningPreset
import QG.Scalar.Laboratory.Communication.Offers.RunBounds
import QG.Scalar.Laboratory.Communication.Offers.TrialLighting
import QG.Scalar.Laboratory.Communication.Offers.OfferDebit
import QG.Scalar.Laboratory.Communication.Offers.OfferFailure

/-! The offer bill for the actual guarded supplementary instrument. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.RunningPreset

open ScalarModel ScalarModel.Lab Canonical.Timing
open Canonical.InstalledSupply (Frame)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q steps : ℕ}
  {δ t : ℝ} {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {F : Canonical.Spares.Frame U.D m} {physical : Frame U F q}
  {Z : Aperture w j d} {install : Program → State x.H} {σ ρ : State x.H}
  {z : Check} {direct : Bool}

local notation "S" => physicalS j

/-- At the guarded offer, the installed entrance cover and the blank
check pay the failure allowance. The same fresh output supplies the
signed charges of every admitted input and the reference blank input. -/
theorem trial_payment (P : RunningPreset E U physical Z steps install σ (.inr z) ρ)
    (hBounds : RunBounds j n δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hCard : Fintype.card β ≤ Fintype.card ScalarModel.Lab.Flag)
    (hPilot : PilotOffer E.D (PresetTable.means E install (.inr z)) S t z.site.accept
      o.compared.write o.compared.row)
    (hRows : t ∈ Icc (-S) (4 * S) → ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    {axes : Set (StageIndex n)} {zero : β} {inputs : Set (State (Register β))}
    (hZero : stateAt zero ∈ inputs)
    (hDisjoint : Disjoint ((E.trialGrid z).slots direct) axes)
    (hAt : o.fresh.supply.localAt o.fresh.split (supportedLabels x
      (Metric.ball (c.length • z.centre S n direct) (c.length * cell S n))))
    (hBlank : ∃ B, E.modes.check {v | ∀ i ∈ axes, v i = 0} B ∧
      1 - probability o.fresh.supply.stock B ≤ δ / 2) :
    Canonical.Timing.offerAt (E.apparatus install) z direct ρ j n δ axes zero inputs
      (E.trialGrid z) t o.fresh := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-S) (4 * S) := ⟨hDate.1, hDate.2.trans hStop⟩
  have hCard32 : Fintype.card β ≤ 32 := hCard.trans (by
    norm_num [ScalarModel.Lab.Flag, ScalarModel.Lab.Letter, Fintype.card_prod, Fintype.card_fin])
  have hCover := (P.dated.trial_covers_before hAlt hBounds.tail hSlab o.stock_reduced).1
  have hBlankBad := o.blankBad_of_entrance_cover ht hBounds.nonneg hBounds.unit hBlank hCover
  obtain ⟨hPre, hPost⟩ := P.dated.trial_lighting o hLocal hAlt ht hCard32 hPilot
    (hRows hSlab) hBounds.tail inputs
  exact o.offerAt_of_charge U P.installed install P.charge hLocal ht hRows hCard
    hBounds.nonneg hBounds.unit hBounds.scale hZero hDisjoint hAt hBlankBad hPre hPost

end QG.Scalar.Measurements.Laboratory.RunningPreset
