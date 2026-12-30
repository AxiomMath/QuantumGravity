import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite

/-! Eventual bounds for all frequencies and sharper bounds on a finite set. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveBoxSchedule {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (H : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ {S : ℝ}, 1 ≤ S → ∀ (T : Finset ℤ) (P : ℤ → Prop)
    {A : Set ℝ} (f : ℕ → ℤ → ℝ → ℝ),
    (∀ᶠ j in atTop, ∀ i : ℤ, ∀ r ∈ A, f j i r ≤ L * (1+|(i:ℝ)|)^4) →
    (∀ i ∈ T, P i → H ≤ S+|(i:ℝ)| → ∀ η > (0:ℝ),
      ∀ᶠ j in atTop, ∀ r ∈ A, f j i r ≤ M/(S+|(i:ℝ)|)^15 + η) →
    ∀ᶠ j in atTop, ∀ r ∈ A,
      (∀ i : ℤ, f j i r ≤ U*(S+|(i:ℝ)|)^4) ∧
      ∀ i ∈ T, P i → f j i r ≤ U/(S+|(i:ℝ)|)^15 := by
  let U := max (L * (max 1 H)^19) (M+1)
  have hLU : L ≤ U := calc
    L ≤ L * (max 1 H)^19 := le_mul_of_one_le_right hL (one_le_pow₀ (le_max_left _ _))
    _ ≤ U := le_max_left _ _
  refine ⟨U, (add_nonneg hM zero_le_one).trans (le_max_right _ _), ?_⟩
  intro S hS T P A f hGrowth hSharp
  let q (i : ℤ) : ℝ := S+|(i:ℝ)|
  have hq (i : ℤ) : 0 < q i :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hS) (abs_nonneg _)
  have hDen (i : ℤ) : 0 < q i^15 := pow_pos (hq i) _
  have hLarge : ∀ᶠ j in atTop, ∀ i ∈ T, P i → H ≤ q i →
      ∀ r ∈ A, f j i r ≤ U / q i^15 := by
    refine T.eventually_all.mpr fun i hi => ?_
    by_cases h : P i ∧ H ≤ q i
    · refine (hSharp i hi h.1 h.2 (1 / q i^15) (one_div_pos.mpr (hDen i))).mono ?_
      intro j hj _ _ r hr
      calc
        _ ≤ M / q i^15 + 1 / q i^15 := hj r hr
        _ = (M+1) / q i^15 := (add_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right
          (le_max_right _ _ : M+1 ≤ U) (hDen i).le
    · exact Eventually.of_forall fun _ hiP hiH => (h ⟨hiP,hiH⟩).elim
  refine (hGrowth.and hLarge).mono ?_
  rintro j ⟨hjGrowth,hjLarge⟩ r hr
  have hj (i : ℤ) : f j i r ≤ L * q i^4 :=
    (hjGrowth i r hr).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (abs_nonneg _)) (add_le_add hS (le_refl |(i:ℝ)|)) _) hL)
  refine ⟨fun i => (hj i).trans (mul_le_mul_of_nonneg_right hLU (pow_nonneg (hq i).le _)), ?_⟩
  intro i hi hiP
  by_cases hiH : H ≤ q i
  · exact hjLarge i hi hiP hiH r hr
  · apply (le_div_iff₀ (hDen i)).mpr
    calc
      _ ≤ (L * q i^4) * q i^15 := mul_le_mul_of_nonneg_right (hj i) (hDen i).le
      _ = L * q i^19 := by rw [mul_assoc, ← pow_add]
      _ ≤ L * (max 1 H)^19 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hq i).le ((lt_of_not_ge hiH).le.trans (le_max_right _ _)) _) hL
      _ ≤ U := le_max_left _ _

end QG.Scalar.Measurements.Stations
