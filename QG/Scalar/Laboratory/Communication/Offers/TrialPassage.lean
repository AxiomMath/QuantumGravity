import QG.Scalar.Laboratory.Communication.Offers.TrialLighting
import QG.Scalar.Laboratory.Communication.Offers.PassageConfidence

/-! The canonical passage for the actual guarded trial offer. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing
open private trial_stop_bounds from QG.Scalar.Laboratory.Communication.Offers.PassageMeshes

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {direct : Bool} {t δ Δ : ℝ} {ρ : State x.H}

local notation "S" => physicalS j

/-- The lit entrance histories and the terminal dial at its on date
give the exact trial passage on the installed command slots. -/
theorem trial_passage (R : DatedRun E E.D install (.inr z) ρ δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press)
    (hLocal : z.local) (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hCard : Fintype.card β ≤ 32)
    (hPilot : PilotOffer E.D (PresetTable.means E install (.inr z)) S t z.site.accept
      o.compared.write o.compared.row)
    (hRows : ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (inputs : Set (State (Register β)))
    (hΔ : S * Δ < δ * window S n) (hWidth : 2 * S / (n : ℝ) ^ 4 < δ * window S n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    trialPassage z (E.trialGrid z) direct (PresetTable.slots E install (.inr z))
      ρ o.fresh inputs S n δ Δ t := by
  obtain ⟨hPre, hPost⟩ :=
    R.trial_lighting o hLocal hAlt ht hCard hPilot hRows hTail inputs
  let stop := z.whenRead S n .second
  have hStop : t ≤ stop := (trial_stop_bounds z direct E.hS E.hn ht).2.1
  have hCell : 0 ≤ cell S n := by
    have hS := E.hS
    unfold cell link
    positivity
  have hWindow : 0 ≤ window S n := by unfold window; positivity
  have hLit := (E.trial_geometry install z).1
  have hSwitch : (E.trialGrid z).endSwitch stop = 1 :=
    (hLit.2.2.2.2.1.2 stop).2.1 rfl (by
      change |stop - stop| ≤ _
      rw [sub_self, abs_zero]
      positivity)
  refine trialPassage_of_covers z (Lab.wiring (E.apparatus install) S n)
    (StageLayout.side (z.site.trial == .sender)) (E.trialGrid z) direct ρ o.fresh inputs
    E.hS E.hn hLocal ht hΔ hWidth hδ hδ' ?_ ?_ ?_
  · intro a ha
    obtain ⟨σ, hσ, hCover, _⟩ := hPre a ha
    exact ⟨σ, hσ, hCover⟩
  · intro input hInput a ha
    obtain ⟨σ, hσ, hCover, _⟩ := hPost input hInput a
      ⟨ha.1, ha.2.trans (le_add_of_nonneg_right hWindow)⟩
    exact ⟨σ, hσ, hCover⟩
  · intro input hInput
    obtain ⟨σ, hσ, _, hCover⟩ := hPost input hInput stop
      ⟨hStop, le_add_of_nonneg_right hWindow⟩
    refine ⟨σ, hσ, ?_⟩
    change covers (E.trialGrid z).endDials σ n
      (targetRow S (E.trialGrid z).endTag (fun _ => 1) stop) δ
    simpa only [targetRow, hSwitch] using hCover

end QG.Scalar.Measurements.Laboratory.DatedRun
