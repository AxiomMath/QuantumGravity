import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! A finite-order Leibniz bound with a small contribution from differentiated coefficients. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveTimeProduct (n : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ A ≥ (1:ℝ), ∀ {j : ℕ}, j ≤ n → ∀ {t C : ℝ}, 0 ≤ C →
      ∀ {f g : ℝ → ℝ}, ContDiffAt ℝ ∞ f t → ContDiffAt ℝ ∞ g t →
      |f t| ≤ C → (∀ i, 0 < i → i ≤ j → |iteratedDeriv i f t| ≤ M) →
      (∀ i ≤ j, |iteratedDeriv i g t| ≤ A^i) →
      |iteratedDeriv j (fun x => f x * g x) t| ≤ (C+ε)*A^j := by
  let A := max 1 (M * (2 : ℝ)^n / ε)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hCost : M * (2 : ℝ)^n ≤ ε * A := by
    rw [mul_comm ε A]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro j hj t C hC f g hf hg hValue hF hG
  let S (i : ℕ) := (j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j-i) g t
  have hLeibniz : iteratedDeriv j (fun x => f x * g x) t =
      (∑ i ∈ Finset.range j, S (i+1)) + f t * iteratedDeriv j g t := by
    rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
    change (∑ i ∈ Finset.range (j+1), S i) = _
    rw [Finset.sum_range_succ']
    simp only [S, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero]
  let B := M * (A^j / A)
  have hB : 0 ≤ B := mul_nonneg hM (div_nonneg (pow_nonneg hApos.le _) hApos.le)
  have hChoose : (∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ)) ≤ (2:ℝ)^j := by
    have hAll : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
      exact_mod_cast Nat.sum_range_choose j
    rw [Finset.sum_range_succ'] at hAll
    rw [← hAll]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hLower : |∑ i ∈ Finset.range j, S (i+1)| ≤ ε * A^j := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, |S (i+1)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Finset.range j, (j.choose (i+1) : ℝ) * B := by
        apply Finset.sum_le_sum
        intro i hi
        have hij : i + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        have hPow : A^(j-(i+1)) ≤ A^j / A := by
          apply (le_div_iff₀ hApos).2
          rw [← pow_succ]
          exact pow_le_pow_right₀ hA (by omega)
        have hBinom : (0:ℝ) ≤ j.choose (i+1) := Nat.cast_nonneg _
        simp only [S, abs_mul, abs_of_nonneg hBinom, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hF (i+1) (Nat.succ_pos i) hij)
            ((hG _ (Nat.sub_le _ _)).trans hPow) (abs_nonneg _) hM) hBinom
      _ ≤ (2 : ℝ)^j * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hChoose hB
      _ ≤ (2 : ℝ)^n * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB
      _ = (M * (2 : ℝ)^n / A) * A^j := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hApos).2 hCost) (pow_nonneg hApos.le _)
  have hMain : |f t * iteratedDeriv j g t| ≤ C * A^j := by
    rw [abs_mul]
    exact mul_le_mul hValue (hG j le_rfl) (abs_nonneg _) hC
  rw [hLeibniz]
  exact (abs_add_le _ _).trans ((add_le_add hLower hMain).trans_eq (by ring))

end QG.Scalar.Measurements.Stations
