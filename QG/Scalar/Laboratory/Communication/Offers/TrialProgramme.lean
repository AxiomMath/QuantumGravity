import QG.Scalar.Laboratory.Communication.Offers.RunningPreset
import QG.Scalar.Laboratory.Communication.Offers.RunBounds
import QG.Scalar.Laboratory.Communication.Offers.TrialPassage
import QG.Scalar.Laboratory.Communication.Offers.OfferMonitor

/-! The canonical trial history on the running preset's trajectory and the actual guarded offer. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.RunningPreset

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n m d q steps : ℕ}
  {t δ : ℝ} {z : Check} {direct : Bool}
  {E : Equipment w (physicalS j) n} {U : Canonical.Timing.StockBand E.modes j δ}
  {F : Canonical.Spares.Frame U.D m} {physical : Canonical.InstalledSupply.Frame U F q}
  {Z : Aperture w j d} {install : Program → State x.H} {σ ρ : State x.H}

local notation "S" => physicalS j

/-- The common preset, monitor and row costs give the complete history
for the same physically installed fresh offer. -/
theorem trial_history (P : RunningPreset E U physical Z steps install σ (.inr z) ρ)
    (hBounds : RunBounds j n δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press) (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) (hCard : Fintype.card β ≤ 32)
    (hPilot : PilotOffer E.D (PresetTable.means E install (.inr z)) S t z.site.accept
      o.compared.write o.compared.row)
    (hRows : t ∈ Icc (-S) (4 * S) → ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (inputs : Set (State (Register β))) :
    Canonical.Timing.trialHistory U Z steps n q P.H z (E.trialGrid z) direct ρ P.τ σ t o.fresh inputs := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-S) (4 * S) := ⟨hDate.1, hDate.2.trans hStop⟩
  obtain ⟨hBefore, hOperated, hFollows⟩ :=
    E.trial_operated_of_rows U P.installed P.triangle P.position P.H P.τ σ
      z direct hLocal ρ ht o.compared hRows P.costs P.centre
  obtain ⟨Y, V, hFactor, hMonitor⟩ := P.monitor
  have hEnclosed := E.trialOffer_enclosed_of_flightMonitor (ε := perCut n steps δ)
    U P.installed Z V hFactor hCard z direct hLocal ρ o inputs ht hRows P.costs hMonitor
  have hPassage := P.dated.trial_passage o hLocal hAlt ht hCard hPilot (hRows hSlab)
    hBounds.tail inputs P.pulse hBounds.width hBounds.nonneg hBounds.unit
  exact ⟨hBefore, hEnclosed, hPassage, comparedTrialOnOrdinary P.installed.symm o.compared,
    hOperated, hFollows⟩

end QG.Scalar.Measurements.Laboratory.RunningPreset
