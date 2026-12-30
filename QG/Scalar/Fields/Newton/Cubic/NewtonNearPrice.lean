import QG.ScalarModel.WordArray
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel

/-! The combined error from at most five near shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The free and near-shell residuals fit the eventual budget after summing
the scalar centres and adding the error in the reconstructed vector. -/
theorem newton_near_price {H : Hilbert} {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ), I.card ≤ 5 →
      ∀ (e : ℝ) (d : ℕ → ℝ) (u w y : H.E) (o : ℕ → H.E) {Z N F : ℝ},
        0 ≤ Z → 0 ≤ N → 0 ≤ F → Z ≤ L ^ (1 / 1024 : ℝ) * N → F ≤ L ^ (1 / 1024 : ℝ) →
        ‖y - (L * e) • u‖ ≤ (1 + M * F) * Z →
        ‖w - (y + ∑ i ∈ I, o i)‖ ≤ (L ^ 3)⁻¹ * Z →
        (∀ i ∈ I, ‖o i - (L * d i) • u‖ ≤ L ^ (1 / 256 : ℝ) * Z) →
        ‖w - (L * (e + ∑ i ∈ I, d i)) • u‖ ≤ L ^ (1 / 128 : ℝ) * N := by
  have hPower := tendsto_rpow_atTop (by norm_num : 0 < (3 / 1024 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPower.eventually_ge_atTop (7 + M)]
    with L hL hLarge
  intro I hCard e d u w y o Z N F hZ _ _ hZN hF hFree hError hShell
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hScalar : (∑ i ∈ I, (L * d i) • u) = (L * ∑ i ∈ I, d i) • u := by
    rw [← Finset.sum_smul, Finset.mul_sum]
  have hSplit :
      w - (L * (e + ∑ i ∈ I, d i)) • u =
        (w - (y + ∑ i ∈ I, o i)) + (y - (L * e) • u) +
          ∑ i ∈ I, (o i - (L * d i) • u) := by
    rw [Finset.sum_sub_distrib, hScalar, mul_add, add_smul]
    abel
  have hSum : ‖∑ i ∈ I, (o i - (L * d i) • u)‖ ≤ 5 * (L ^ (1 / 256 : ℝ) * Z) := calc
    _ ≤ ∑ _i ∈ I, L ^ (1 / 256 : ℝ) * Z := norm_sum_le_of_le _ hShell
    _ = (I.card : ℝ) * (L ^ (1 / 256 : ℝ) * Z) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
  have hOne : 1 ≤ L ^ (1 / 256 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hInv : (L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hFNear : F ≤ L ^ (1 / 256 : ℝ) :=
    hF.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hCoefficient : (L ^ 3)⁻¹ + (1 + M * F) + 5 * L ^ (1 / 256 : ℝ) ≤
      (7 + M) * L ^ (1 / 256 : ℝ) := by
    have hInteraction := mul_le_mul_of_nonneg_left hFNear hM
    linarith only [hInv, hOne, hInteraction]
  calc
    ‖w - (L * (e + ∑ i ∈ I, d i)) • u‖ ≤
        (L ^ 3)⁻¹ * Z + (1 + M * F) * Z + 5 * (L ^ (1 / 256 : ℝ) * Z) := by
      rw [hSplit]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hError hFree)) hSum)
    _ = ((L ^ 3)⁻¹ + (1 + M * F) + 5 * L ^ (1 / 256 : ℝ)) * Z := by ring
    _ ≤ ((7 + M) * L ^ (1 / 256 : ℝ)) * Z := mul_le_mul_of_nonneg_right hCoefficient hZ
    _ ≤ (L ^ (3 / 1024 : ℝ) * L ^ (1 / 256 : ℝ)) * (L ^ (1 / 1024 : ℝ) * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hLarge (by positivity)) hZN hZ (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      norm_num

end QG.Scalar.Fields
