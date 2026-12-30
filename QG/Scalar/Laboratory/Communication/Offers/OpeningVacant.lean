import QG.Scalar.Laboratory.Communication.Offers.PresetTable
import QG.Scalar.Laboratory.Communication.Offers.OfferDates
import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! The all-zero ordinary column at each actual guarded opening. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Program cell offer window)
open private offer_window_nonneg from QG.Scalar.Laboratory.Communication.Offers.OfferDates

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  (E : Equipment w (physicalS j) n) (install : Program → State x.H)
  {D : Ordinary E.modes} {G : ℝ → Unitary x.H x.H}

local notation "S" => physicalS j

/-- Before a main opening the gate path either stays quiet or performs
the blank stage-to-entry transfer. -/
theorem main_opening_vacant (s : Program)
    (C : Circle D S ε (means E install (.inl s)) (gates E install (.inl s)) (slots E install (.inl s)))
    (hG : GateDerivative C G) (hInit : ∀ z, G (-1) z = z) (hd : 4 ∣ n) {t : ℝ}
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) (v : D.rem.E) :
    G (t / S) (D.V 0 v) = D.V 0 v := by
  revert C
  simp only [gates, slots, Sum.elim_inl]
  intro C hG
  have hQuiet (h : s.trial = .long ∨ s.trial = .writer) : G (t / S) (D.V 0 v) = D.V 0 v := by
    have hDate : t ∈ Icc (-S) t := ⟨(main_offer_dates s E.hS E.hn ht).1.1, le_rfl⟩
    exact (gatePart_opening_quiet C h E.hS E.hn hd ht hDate hG (D.V 0 v)).trans (hInit _)
  have hDirect (h : s.trial = .receiver ∨ s.trial = .sender) :
      G (t / S) (D.V 0 v) = D.V 0 v := by
    obtain ⟨V, hV, hOpen⟩ := gatePart_opening_direct C h E.hS E.hn ht hG
    rw [hOpen, hInit]
    exact gateTransfer_vacant V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
      (StageLayout.stage_port_separate s .entry) hV 0 (fun _ _ => rfl) (fun _ _ => rfl) v
  cases hs : s.trial with
  | long => exact hQuiet (Or.inl hs)
  | writer => exact hQuiet (Or.inr hs)
  | receiver => exact hDirect (Or.inl hs)
  | sender => exact hDirect (Or.inr hs)

/-- The gate path fixes the vacant ordinary column at each applicable
standby, paired, record or memory offer. -/
theorem trial_opening_vacant (z : Check)
    (C : Circle D S ε (means E install (.inr z)) (gates E install (.inr z)) (slots E install (.inr z)))
    (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    (direct : Bool) (hLocal : z.local) (hAlt : z.alternative direct) {t : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n) (v : D.rem.E) :
    G (t / S) (D.V 0 v) = D.V 0 v := by
  revert C
  simp only [gates, slots, trialSteps, Sum.elim_inr]
  intro C hG
  have hRead : |z.whenRead S n .entry - z.whenRead S n .entry| ≤ window S n := by
    rw [sub_self, abs_zero]
    exact offer_window_nonneg E.hS E.hn
  have hBlank : MainRailVacant (0 : StageIndex n → ℕ) := fun _ _ _ => rfl
  cases hz : z.port with
  | standby =>
    exact (gatePart_trial_standby_basis C hz hLocal E.hS E.hn direct ht hRead hG hInit hBlank v (0, 0)).1
  | paired =>
    exact (gatePart_trial_paired_entry_basis C hz E.hS E.hn direct ht hRead hG hInit hBlank v (0, 0)).1
  | record last =>
    exact (gatePart_trial_record_memory_opening C (last := last) (Or.inl hz) hAlt E.hS E.hn ht hG
      (D.V 0 v)).trans (hInit _)
  | memory last =>
    exact (gatePart_trial_record_memory_opening C (last := last) (Or.inr hz) hAlt E.hS E.hn ht hG
      (D.V 0 v)).trans (hInit _)

end QG.Scalar.Measurements.Laboratory.PresetTable
