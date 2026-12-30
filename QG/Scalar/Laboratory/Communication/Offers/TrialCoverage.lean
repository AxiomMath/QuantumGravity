import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.PilotCoverage
import QG.Scalar.Laboratory.Communication.Offers.PilotOfferCoverage

/-! Coverage on the installed trial entrance and terminal dials. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing
open PresetTable (means covers_of_datedBefore covers_of_datedBranches_trial)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {direct : Bool} {a t δ : ℝ} {ρ σ : State x.H}

local notation "S" => physicalS j
local notation "Q" => E.trialGrid z
local notation "y" => means E install (Sum.inr z)

private theorem trial_lit_of_covers (hAlt : z.alternative direct)
    (ha : a ∈ Icc (-S) (4 * S))
    (hCover : ∀ (P : Pilot (StageIndex n)) (W : Dials E.modes P) (target : Values),
      (∀ i : Fin 10, P i ∈ StageLayout.pilotModes n) →
      (∀ i : Fin 10, y (P i) (a / S) = gain n * target i) →
      covers W σ n target δ) :
    let p := (Q).entrance direct
    covers p.dials σ n (targetRow S p.tag p.switch a) δ ∧
      covers (Q).endDials σ n (targetRow S (Q).endTag (Q).endSwitch a) δ := by
  have hDate : a / S ∈ Icc (-1 : ℝ) 4 :=
    ⟨(le_div_iff₀ E.hS).mpr (by simpa only [neg_mul, one_mul] using ha.1),
      (div_le_iff₀ E.hS).mpr ha.2⟩
  have hTime : S * (a / S) = a := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ E.hS.ne']
  obtain ⟨_, _, _, _, _, hLighting⟩ := PresetTable.trialMeans_realized install E z
  have hCenter := ((hLighting direct hAlt).2.2.2.2 (a / S) hDate).2
  rw [hTime] at hCenter
  have hEntry (i : Fin 10) : ((Q).entrance direct).entry i ∈ StageLayout.pilotModes n :=
    StageLayout.mem_pilotModes.mpr ⟨StageLayout.trialEntranceCenter E.hn z direct, 0, i, rfl⟩
  have hEnd (i : Fin 10) : (Q).terminal i ∈ StageLayout.pilotModes n :=
    StageLayout.mem_pilotModes.mpr ⟨StageLayout.trialTerminalCenter E.hn z, 1, i, rfl⟩
  exact ⟨hCover _ ((Q).entrance direct).dials _ hEntry (fun i => (hCenter i).1),
    hCover _ (Q).endDials _ hEnd (fun i => (hCenter i).2)⟩

/-- The trial entrance and terminal covers hold on every reduced
presentation of the waited stock, including the actual offer stock. -/
theorem trial_covers_before (R : DatedRun E E.D install (.inr z) ρ δ)
    (hAlt : z.alternative direct)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (ha : a ∈ Icc (-S) (4 * S))
    (hOut : Reduced (waitMap x ((a + S) * c.length)) ρ σ) :
    let p := (Q).entrance direct
    covers p.dials σ n (targetRow S p.tag p.switch a) δ ∧
      covers (Q).endDials σ n (targetRow S (Q).endTag (Q).endSwitch a) δ :=
  trial_lit_of_covers (install := install) hAlt ha fun _ W target hAddress hCenter =>
    covers_of_datedBefore W R.gauge R.drive R.derivative R.initial
      (R.before a ha) hOut target hAddress hCenter hTail

/-- Both covers hold on every reduced presentation of the actual
supplementary output, for any mixed input of its finite register. -/
theorem trial_covers_after (R : DatedRun E E.D install (.inr z) ρ δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hCard : Fintype.card β ≤ 32)
    (hPilot : PilotOffer E.D y S t z.site.accept o.compared.write o.compared.row)
    (hRows : ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (ha : a ∈ Icc t (4 * S)) {input : State (Register β)}
    (hOut : Reduced (o.fresh.output (a - t)) input σ) :
    let p := (Q).entrance direct
    covers p.dials σ n (targetRow S p.tag p.switch a) δ ∧
      covers (Q).endDials σ n (targetRow S (Q).endTag (Q).endSwitch a) δ := by
  have hDate := (trial_offer_dates z direct E.hS E.hn hLocal ht).1
  have hFlags := R.trial_flags o hLocal hAlt ht hPilot hRows a ha
  refine trial_lit_of_covers (install := install) hAlt ⟨hDate.1.trans ha.1, ha.2⟩ fun _ W target hAddress hCenter => ?_
  exact covers_of_datedBranches_trial W R.gauge R.drive R.derivative o.compared
    hPilot hFlags o.stock_reduced hOut target hAddress hCenter hCard hTail

end QG.Scalar.Measurements.Laboratory.DatedRun
