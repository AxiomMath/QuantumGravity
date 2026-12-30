import QG.Scalar.Fields.Newton.Activation.NewtonSandwichPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The error budget of a scaled ordered Gram sandwich. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- First-order column errors for both factors give the eventual Gram-shell
budget. The middle scalar is controlled through the middle column itself. -/
private theorem newton_gram_price_active {H : Hilbert} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {r N : ℝ}, 0 ≤ r → r ≤ B * L → 0 ≤ N →
      ∀ {E T : Op H} {s t : ℝ} {u : H.E}, ‖E‖ ≤ A → |s| ≤ A → ‖T‖ ≤ C →
      ‖E u - s • u‖ ≤ L ^ (-1 + 1 / 512 : ℝ) * N →
      (s ≠ 0 → ‖T u - t • u‖ ≤ L ^ (-1 + 1 / 512 : ℝ) * N) →
      ‖(r • (E * T * E)) u - (L * (r / L * s ^ 2 * t)) • u‖ ≤
        L ^ (1 / 256 : ℝ) * N := by
  let P := 2 * A * C + 3 * A ^ 2
  have hP : 0 ≤ P := by positivity
  have hGrowth := tendsto_rpow_atTop (by norm_num : 0 < (1 / 512 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrowth.eventually_ge_atTop (B * P)]
    with L hL hLarge
  intro r N hr hrL hN E T s t u hE hs hT he ht
  have hLpos := zero_lt_one.trans_le hL
  let δ := L ^ (-1 + 1 / 512 : ℝ) * N
  have hδ : 0 ≤ δ := by positivity
  have hSandwich : ‖(E * T * E) u - (s ^ 2 * t) • u‖ ≤ P * δ := by
    by_cases h : s = 0
    · subst s
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_smul, sub_zero] at he ⊢
      have hu : ‖E u‖ ≤ δ := he
      have hTE : ‖T (E u)‖ ≤ C * δ :=
        (T.le_opNorm _).trans (mul_le_mul hT hu (norm_nonneg _) hC)
      change ‖E (T (E u))‖ ≤ _
      refine (E.le_opNorm _).trans ((mul_le_mul hE hTE (norm_nonneg _) hA).trans ?_)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hδ
      dsimp only [P]
      nlinarith only [mul_nonneg hA hC, sq_nonneg A]
    · simpa only [P, δ, add_mul] using newton_sandwich_price hA hC hE hs hT he (ht h)
  have hScalar : L * (r / L * s ^ 2 * t) = r * (s ^ 2 * t) := by
    field_simp
  have hExp : L * L ^ (-1 + 1 / 512 : ℝ) = L ^ (1 / 512 : ℝ) := by
    calc
      _ = L ^ (1 : ℝ) * L ^ (-1 + 1 / 512 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hLpos]; norm_num
  rw [hScalar]
  change ‖r • (E * T * E) u - (r * (s ^ 2 * t)) • u‖ ≤ _
  rw [mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    _ ≤ r * (P * δ) := mul_le_mul_of_nonneg_left hSandwich hr
    _ ≤ (B * L) * (P * δ) := mul_le_mul hrL le_rfl (mul_nonneg hP hδ) (mul_nonneg hB hLpos.le)
    _ = (B * P) * L ^ (1 / 512 : ℝ) * N := by
      dsimp only [δ]
      rw [show (B * L) * (P * (L ^ (-1 + 1 / 512 : ℝ) * N)) =
        (B * P) * (L * L ^ (-1 + 1 / 512 : ℝ)) * N by ring, hExp]
    _ ≤ (L ^ (1 / 512 : ℝ) * L ^ (1 / 512 : ℝ)) * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) hN
    _ = _ := by rw [← Real.rpow_add hLpos]; norm_num

/-- Uniform Gram estimate when the middle column is available everywhere. -/
theorem newton_gram_price {H : Hilbert} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {r N : ℝ}, 0 ≤ r → r ≤ B * L → 0 ≤ N →
      ∀ {E T : Op H} {s t : ℝ} {u : H.E}, ‖E‖ ≤ A → |s| ≤ A → ‖T‖ ≤ C →
      ‖E u - s • u‖ ≤ L ^ (-1 + 1 / 512 : ℝ) * N →
      ‖T u - t • u‖ ≤ L ^ (-1 + 1 / 512 : ℝ) * N →
      ‖(r • (E * T * E)) u - (L * (r / L * s ^ 2 * t)) • u‖ ≤
        L ^ (1 / 256 : ℝ) * N := by
  filter_upwards [newton_gram_price_active (H := H) hA hB hC] with L h
  intro r N hr hrL hN E T s t u hE hs hT he ht
  exact h hr hrL hN hE hs hT he (fun _ => ht)

end QG.Scalar.Fields
