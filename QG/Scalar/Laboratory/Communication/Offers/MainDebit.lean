import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Communication.Offers.PassageDebit
import QG.Scalar.Laboratory.Controls.Calendar
import QG.Scalar.Laboratory.Controls.LabClockReadout

/-! The main opening at the actual unmonitored guard state. Read the
clock and charge the angle error on that state. Use the same field
outputs as the joint timing tests for the signed bill. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing

theorem guard_budget {δ : ℝ} {n : ℕ} (hn : 4 ≤ n) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (δ / ((n : ℝ) + 1)^8)^2 ≤ min (δ/2) (n : ℝ)⁻¹ := by
  have h₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℝ) < n := by linarith
  have h₁ : (n : ℝ) ≤ ((n : ℝ)+1)^8 := by
    refine le_trans (le_add_of_nonneg_right zero_le_one) ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ (n:ℝ)+1 by linarith) (show 1 ≤ 8 by decide)
  have h₂ : δ / ((n : ℝ)+1)^8 ≤ δ/2 :=
    div_le_div_of_nonneg_left hδ (by norm_num) (by linarith)
  have h₃ : δ / ((n : ℝ)+1)^8 ≤ 1 := h₂.trans (by linarith)
  have h := mul_le_of_le_one_right (by positivity : 0 ≤ δ/((n:ℝ)+1)^8) h₃
  rw [pow_two]
  apply h.trans
  rw [← one_div]
  exact le_min h₂ ((div_le_div_of_nonneg_right hδ' (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one h₀ h₁))

namespace Equipment

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}
  (E : Equipment w S n) (install : Program → State x.H)

local notation "T" => E.apparatus install

/-- A simultaneous reading at the opening face, combined with half
the error allowance on initial occupancy, pays the two main guard tests. -/
theorem guard_checks (s : Program) {t δ : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hTiming : timing (E.grid install s) s S δ ((T).label s) ((T).switch s) t
      (install s) (E.opening install s t))
    (hBlank : ∃ P, E.modes.check {a | ∀ i j, a (StageLayout.origin s i j) = 0} P ∧
      1 - probability (E.opening install s t).supply.stock P ≤ δ/2) :
    clockRead T s S n t (E.opening install s t).supply.stock ∧ (E.opening install s t).fails s δ := by
  have hLeft := (QG.Scalar.Laboratory.main_opening_clockBounds s E.hS E.hn ht).1
  have hd : 0 < cell S n := by
    have := E.positive
    have := E.hS
    unfold cell link
    positivity
  obtain ⟨ρ, hρ, hCover, _⟩ := hTiming.1 t ⟨by linarith, le_rfl⟩
  have hσ := E.stock_reduced install s t
  have hW : covers (E.source s).physical (E.opening install s t).supply.stock n
      (targetRow S (QG.Scalar.Laboratory.mainTag s) (QG.Scalar.Laboratory.mainSourceSwitch s S n) t) δ := by
    unfold covers probability
    rw [hσ, ← hρ]
    exact hCover
  have hBudget := guard_budget E.hn hδ hδ'
  refine ⟨QG.Scalar.Laboratory.labClockRead_of_covers T s S n t δ _ (E.source s).physical hW
    (hBudget.trans (min_le_right _ _)), ?_⟩
  have hTarget : targetRow S (QG.Scalar.Laboratory.mainTag s) (QG.Scalar.Laboratory.mainSourceSwitch s S n) t =
      targetRow S (QG.Scalar.Laboratory.mainTag s) (fun _ => if s.accept then 1 else 0) t := by
    unfold targetRow
    rw [StageLighting.source_switch_at_offer E.hn E.hS s t ht]
  rw [hTarget] at hW
  obtain ⟨P, hP, hCost⟩ := hBlank
  obtain ⟨P', hP', hFail⟩ := QG.Scalar.Laboratory.labAngleOpening_fails E.J (E.source s).physical
    (StageLayout.origin s) (origin_live s) (origin_spare s) (stock (S := S) install s t)
    s E.positive S (QG.Scalar.Laboratory.mainTag s) t P hP hCost hW
  refine ⟨P', hP', hFail.trans ?_⟩
  linarith only [hBudget.trans (min_le_left _ _)]

end Equipment

namespace Equipment

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  (E : Equipment w (physicalS j) n) (install : Program → State x.H)

local notation "T" => E.apparatus install

/-- Guard and passage on the original programme, for all allowed inputs.
Only the initial shell event, initial blank cost, joint timing and the
four-charge square estimates on the two physical faces enter this bill. -/
theorem program_debit (s : Program) {t δ : ℝ} (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hScale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ))
    (hStock : installedStock x j (install s) δ)
    (hBlank : ∃ P, E.modes.check {a | ∀ i k, a (StageLayout.origin s i k) = 0} P ∧
      1 - probability (E.opening install s t).supply.stock P ≤ δ/2)
    (hTiming : timing (E.grid install s) s (physicalS j) δ ((T).label s) ((T).switch s) t
      (install s) (E.opening install s t))
    (hBefore : ∀ a ∈ Icc (-(physicalS j)) t, chargeError x (stock (S := (physicalS j)) install s a)
      (c.mass*baseMass j, 0) (δ/4*c.mass))
    (hAfter : ∀ input ∈ allowed, ∀ a ∈ Icc t (terminal s (physicalS j) n .second + window (physicalS j) n),
      ∀ ρ, Reduced ((E.opening install s t).localOutput (a-t)) input ρ →
        chargeError x ρ (c.mass*baseMass j, 0) (δ/4*c.mass)) :
    programDebit T s j n δ t := by
  have hc : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hr : 0 ≤ δ/4*c.mass := by positivity
  have hLeft := (QG.Scalar.Laboratory.main_opening_clockBounds s E.hS E.hn ht).1
  have hd : 0 ≤ cell (physicalS j) n := by unfold cell link physicalS; positivity
  have hσ := hBefore t ⟨by linarith, le_rfl⟩
  have hFin := (finiteCharge_fourMean_of_chargeError hr hσ).1
  obtain ⟨hRead, hFail⟩ := E.guard_checks install s ht hδ hδ' hTiming hBlank
  refine ⟨E.stock_reduced install s t, hFin, hStock, hRead, hFail, ?_, ?_⟩
  · intro a ha
    exact ⟨stock (S := (physicalS j)) install s a, E.stock_reduced install s a,
      (finiteCharge_fourMean_of_chargeError hr (hBefore a ha)).1,
      prices_of_chargeError hScale hδ hδ' (hBefore a ha) hσ⟩
  · intro input hi a ha
    have h₀ := basisAllowed (0, 0)
    obtain ⟨actual, ho, _⟩ := hTiming.2 input hi a ha
    obtain ⟨blank, hb, _⟩ := hTiming.2 _ h₀ a ha
    have hActual := hAfter input hi a ha actual ho
    have hVacant := hAfter _ h₀ a ha blank hb
    unfold Opening.localOutput at ho hb
    rw [mul_comm (a-t)] at ho hb
    exact ⟨_, _, passageDebit_of_reduced_chargeErrors (0, 0) hScale hδ hδ' hFin
      ho hb hActual hVacant⟩

end Equipment
end QG.Scalar.Measurements.Laboratory
