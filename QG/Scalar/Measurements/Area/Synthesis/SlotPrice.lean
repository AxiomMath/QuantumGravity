import QG.Scalar.Measurements.Area.Synthesis.SlotPointwise

/-! Scalar cardinality and difference prices of the slot mesh. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

theorem slot_choice_count_le (k n : ℕ) :
    (Fintype.card (SlotChoice k n) : ℝ) ≤ Real.exp ((k : ℝ) * (n+1)) := by
  classical
  rw [slot_choice_card k n, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem slot_grid_count_le {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {U R P : ℝ} (hR : 0 ≤ R)
    (hN : 2 * (N : ℝ) + 1 ≤ 2*P / slotSpacing U R + 3) :
    (Fintype.card (ι → MeshCoordinate N) : ℝ) ≤
      Real.exp (Fintype.card ι * (2*P+3+U^16*R/4)) := by
  rw [mesh_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine hN.trans ?_
  have hExp : 1 ≤ Real.exp (U^16*R/4) := Real.one_le_exp_iff.mpr (by positivity)
  have hρ : (slotSpacing U R)⁻¹ = Real.exp (U^16*R/4) := by
    rw [slotSpacing, slotStep, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv, hρ, Real.exp_add]
  calc
    _ ≤ (2*P+3) * Real.exp (U^16*R/4) := by linarith only [mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

/-- A common log price bounds the unsigned sums for the operator norm
and the Gaussian fourth norm. -/
theorem slot_mesh_sum_budget {κ : Type} [Fintype κ] {k n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ ≤ 2) (A C : κ → SlotChoice k n → ℝ)
    (pGrid pChoice pStep pLeft pVertex : ℝ)
    (hGrid : (Fintype.card κ : ℝ) ≤ Real.exp pGrid)
    (hChoice : (Fintype.card (SlotChoice k n) : ℝ) ≤ Real.exp pChoice)
    (hStep : 2/δ ≤ Real.exp pStep)
    (hA : ∀ i j, A i j ≤ Real.exp pLeft)
    (hC₀ : ∀ i j, 0 ≤ C i j) (hC : ∀ i j, C i j ≤ Real.exp pVertex) :
    (∑ i, ∑ j, A i j * ((2 / δ) ^ (slotLegs j).card * C i j)) ≤
      Real.exp (pGrid + pChoice + (2*k : ℝ)*pStep + pLeft + pVertex) := by
  have hBase : 1 ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδ₂)
  have hPow (j : SlotChoice k n) : (2 / δ) ^ (slotLegs j).card ≤ (Real.exp pStep)^(2*k) :=
    (pow_le_pow_right₀ hBase (slotLegs_card_le j)).trans (pow_le_pow_left₀ (by positivity) hStep _)
  calc
    _ ≤ ∑ _ : κ, ∑ _ : SlotChoice k n,
          Real.exp pLeft * ((Real.exp pStep)^(2*k) * Real.exp pVertex) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact mul_le_mul (hA i j)
        (mul_le_mul (hPow j) (hC i j) (hC₀ i j) (by positivity))
        (mul_nonneg (by positivity) (hC₀ i j)) (Real.exp_pos _).le
    _ = (Fintype.card κ : ℝ) * ((Fintype.card (SlotChoice k n) : ℝ) *
          (Real.exp pLeft * ((Real.exp pStep)^(2*k) * Real.exp pVertex))) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Real.exp pGrid * (Real.exp pChoice *
          (Real.exp pLeft * ((Real.exp pStep)^(2*k) * Real.exp pVertex))) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      push_cast
      ring

theorem slot_step_count {U R : ℝ} :
    2 / slotStep U R = Real.exp (Real.log 2 + U^16*R/8) := by
  unfold slotStep
  rw [show -(U^16*R)/8 = -(U^16*R/8) by ring]
  exact mesh_difference_step_price _

/-- Add the two exponential price budgets before charging the event
mass, or before taking the final logarithm of the operator price. -/
theorem slot_exp_add_budget {a b p : ℝ} (ha : a ≤ Real.exp p) (hb : b ≤ Real.exp p) :
    a + b ≤ Real.exp (Real.log 2 + p) := by
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  linarith only [ha, hb]

end QG.Scalar.Measurements.Area.Synthesis
