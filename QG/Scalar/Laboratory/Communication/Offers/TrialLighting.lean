import QG.Scalar.Laboratory.Communication.Offers.TrialCoverage
import QG.Scalar.BlackHoles.Records.Memory.Processing

/-! Reached trial states through the full terminal window of a guarded offer. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing Witness Records
open PresetTable (means)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {direct : Bool} {t δ : ℝ} {ρ : State x.H}

local notation "S" => physicalS j

/-- The actual trial stock and the actual fresh output admit reduced
presentations with both covers at every date required by the offer. -/
theorem trial_lighting (R : DatedRun E E.D install (.inr z) ρ δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hCard : Fintype.card β ≤ 32)
    (hPilot : PilotOffer E.D (means E install (.inr z)) S t z.site.accept
      o.compared.write o.compared.row)
    (hRows : ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (inputs : Set (State (Register β))) :
    let grid := E.trialGrid z
    let p := grid.entrance direct
    let lit := fun a σ =>
      covers p.dials σ n (targetRow S p.tag p.switch a) δ ∧
      covers grid.endDials σ n (targetRow S grid.endTag grid.endSwitch a) δ
    (∀ a ∈ Icc (-S) t, ∃ σ, Reduced (waitMap x ((a + S) * c.length)) ρ σ ∧ lit a σ) ∧
      ∀ input ∈ inputs, ∀ a ∈ Icc t (z.whenRead S n .second + window S n),
        ∃ σ, Reduced (o.fresh.output (a - t)) input σ ∧ lit a σ := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  dsimp only
  refine ⟨?_, ?_⟩
  · intro a ha
    let σ := inFrame (x.wait ((a + S) * c.length)) ρ
    have hOut : Reduced (waitMap x ((a + S) * c.length)) ρ σ := Witness.pushed _ _
    exact ⟨σ, hOut, R.trial_covers_before hAlt hTail ⟨ha.1, ha.2.trans (hDate.2.trans hStop)⟩ hOut⟩
  · intro input _ a ha
    let C := postChannel (postChannel o.fresh.supply.output o.fresh.split.left)
      (rotation (x.wait (c.length * (a - t))))
    obtain ⟨σ, hσ⟩ := channelState C input
    have hOut : Reduced (o.fresh.output (a - t)) input σ := by
      intro B
      simpa only [C, postChannel_pull, rotationPull, waitMap, Function.comp_apply, Fresh.output]
        using (hσ B).symm
    exact ⟨σ, hOut, R.trial_covers_after o hLocal hAlt ht hCard hPilot hRows hTail
      ⟨ha.1, ha.2.trans hStop⟩ hOut⟩

end QG.Scalar.Measurements.Laboratory.DatedRun
