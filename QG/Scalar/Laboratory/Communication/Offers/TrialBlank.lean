import QG.Scalar.Laboratory.Communication.Offers.DatedOffers
import QG.Scalar.Laboratory.Communication.Offers.PilotCoverage
import QG.Scalar.Laboratory.Communication.Offers.BlankChecks

/-! Vacancy costs of the four actual guarded supplementary offers. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {z : Check} {ρ : State x.H} {t δ : ℝ}

local notation "S" => physicalS j
local notation "T" => E.apparatus install

private theorem trial_blank_columns (R : DatedRun E E.D install (.inr z) ρ δ)
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {direct : Bool} (o : TrialOffer E z direct ρ t press) (hLocal : z.local)
    (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ v : ℕ → x.H.E,
      (∀ i l, l ∉ StageLayout.pilotModes n → v i ∈ zeroOccupation E.D.toColumns l) ∧
      (∑' i, ENNReal.ofReal (‖o.fresh.supply.stock.vec i - R.J (v i)‖ ^ 2)) ≤
        ENNReal.ofReal (δ / 2) := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-S) (4 * S) := ⟨hDate.1, hDate.2.trans hStop⟩
  have hFix : ∀ u ∈ range (E.D.V 0), R.G (t / S) u = u := by
    rintro _ ⟨v, rfl⟩
    exact PresetTable.trial_opening_vacant E install z R.C R.derivative R.initial direct hLocal hAlt ht v
  obtain ⟨v, hZero, hError⟩ := PresetTable.blank_columns_of_datedBefore (R.before t hSlab) hFix
  refine ⟨v, hZero, ?_⟩
  rw [o.stock_eq]
  simpa only [centreColumnError, bareColumn, Witness.inFrame, Function.comp_apply,
    mul_comm c.length (t + S)] using hError.trans (ENNReal.ofReal_le_ofReal hBudget)

/-- The selected standby station passes its joint vacancy check on
the actual guarded stock with failure probability at most half the budget. -/
theorem standby_blank (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (hz : z.port = .standby) (direct : Bool)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry ((T).station (if direct then 1 else 0))),
      a l = 0} P ∧ 1 - probability (E.standbyOffer install z direct ρ t).fresh.supply.stock P ≤ δ / 2 := by
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  obtain ⟨v, hZero, hError⟩ :=
    trial_blank_columns R (E.standbyOffer install z direct ρ t) hLocal hAlt ht hBudget
  exact E.standbyBlank_of_gauged_columns install z E.D R.gauge ρ t v hδ hZero direct hError

/-- Either selected paired entrance passes its joint vacancy check on
the actual guarded stock with failure probability at most half the budget. -/
theorem paired_blank (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (hz : z.port = .paired) (direct : Bool)
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry
      (if direct then (T).rails z.site .entry else StageLayout.side (z.site.trial == .sender))),
      a l = 0} P ∧ 1 - probability (E.pairedOffer install z direct ρ t).fresh.supply.stock P ≤ δ / 2 := by
  have hAlt : z.alternative direct := by simp [Check.alternative, hz]
  obtain ⟨v, hZero, hError⟩ :=
    trial_blank_columns R (E.pairedOffer install z direct ρ t) hLocal hAlt ht hBudget
  exact E.pairedBlank_of_gauged_columns install z E.D R.gauge ρ t v hδ hZero direct hError

/-- The selected memory rails pass their joint vacancy check on the
actual guarded stock with failure probability at most half the budget. -/
theorem memory_blank (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (last : Bool) (hz : z.port = .memory last)
    (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ P, E.modes.check {a | ∀ l ∈ range (Function.uncurry
      ((T).rails z.site (if last then .second else .first))), a l = 0} P ∧
      1 - probability (E.memoryOffer install z last ρ t).fresh.supply.stock P ≤ δ / 2 := by
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  obtain ⟨v, hZero, hError⟩ :=
    trial_blank_columns R (E.memoryOffer install z last ρ t) hLocal hAlt ht hBudget
  exact E.memoryBlank_of_gauged_columns install z E.D R.gauge ρ t v hδ hZero last hError

/-- The selected record-writing modes pass their joint vacancy check on
the actual guarded stock with failure probability at most half the budget. -/
theorem record_blank (R : DatedRun E E.D install (.inr z) ρ δ)
    (hLocal : z.local) (last : Bool) (hz : z.port = .record last)
    (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hBudget : clockProjectionBudget n 32 δ ≤ δ / 2) :
    ∃ P, E.modes.check {a | ∀ l ∈ recordAddresses ((T).write z.site) last, a l = 0} P ∧
      1 - probability (E.recordOffer install z last ρ t).fresh.supply.stock P ≤ δ / 2 := by
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  obtain ⟨v, hZero, hError⟩ :=
    trial_blank_columns R (E.recordOffer install z last ρ t) hLocal hAlt ht hBudget
  exact E.recordBlank_of_gauged_columns install z E.D R.gauge ρ t v hδ hZero last hError

end QG.Scalar.Measurements.Laboratory.DatedRun
