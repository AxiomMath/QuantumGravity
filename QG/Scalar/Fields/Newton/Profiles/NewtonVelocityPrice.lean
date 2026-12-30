import QG.ScalarModel.WordArray
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel

/-! The velocity-corrected residual from at most five near shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The reconstructed vector has the summed centre and the exact velocity
correction, with the combined error controlled by the eventual decay rate. -/
theorem newton_velocity_price {H : Hilbert} :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ), I.card ≤ 5 →
      ∀ (U : Unitary H H) (h e d : ℝ) (b : ℕ → ℝ) (v u K w l q : H.E) (x y o : ℕ → H.E),
        d = e + ∑ i ∈ I, b i →
        h • u = -L • (l + ∑ i ∈ I, x i) →
        K = q + ∑ i ∈ I, y i →
        ‖w - (U ((L * e) • v + l + L⁻¹ • q) + ∑ i ∈ I, o i)‖ ≤ (L ^ 3)⁻¹ * L →
        (∀ i ∈ I, ‖o i - U ((L * b i) • v + x i + L⁻¹ • y i)‖ ≤ L ^ (-255 / 128 : ℝ)) →
        ‖w - U ((L * d) • v + L⁻¹ • (K - h • u))‖ ≤ L ^ (-127 / 64 : ℝ) := by
  have hPower := tendsto_rpow_atTop (by norm_num : 0 < (1 / 128 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPower.eventually_ge_atTop 6] with L hL hLarge
  intro I hCard U h e d b v u K w l q x y o hd hVelocity hK hError hShell
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let base : H.E := (L * e) • v + l + L⁻¹ • q
  let shell (i : ℕ) : H.E := (L * b i) • v + x i + L⁻¹ • y i
  have hScalar : (∑ i ∈ I, (L * b i) • v) = (L * ∑ i ∈ I, b i) • v := by
    rw [← Finset.sum_smul, Finset.mul_sum]
  have hScale : L⁻¹ • (L • (l + ∑ i ∈ I, x i)) = l + ∑ i ∈ I, x i := by
    rw [smul_smul, inv_mul_cancel₀ hLpos.ne', one_smul]
  have hCentre : (L * d) • v + L⁻¹ • (K - h • u) = base + ∑ i ∈ I, shell i := by
    dsimp only [base, shell]
    rw [hd, hVelocity, hK, neg_smul, sub_neg_eq_add, smul_add, hScale, smul_add, mul_add, add_smul,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hScalar, ← Finset.smul_sum]
    abel
  have hSplit :
      w - U ((L * d) • v + L⁻¹ • (K - h • u)) =
        (w - (U base + ∑ i ∈ I, o i)) + ∑ i ∈ I, (o i - U (shell i)) := by
    rw [hCentre, map_add, map_sum, Finset.sum_sub_distrib]
    abel
  change ‖w - (U base + ∑ i ∈ I, o i)‖ ≤ _ at hError
  change ∀ i ∈ I, ‖o i - U (shell i)‖ ≤ _ at hShell
  have hSum : ‖∑ i ∈ I, (o i - U (shell i))‖ ≤ 5 * L ^ (-255 / 128 : ℝ) := calc
    _ ≤ ∑ _i ∈ I, L ^ (-255 / 128 : ℝ) := norm_sum_le_of_le _ hShell
    _ = (I.card : ℝ) * L ^ (-255 / 128 : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
  have hErrorPower : (L ^ 3)⁻¹ * L = L ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hLpos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hLpos.ne']
  calc
    ‖w - U ((L * d) • v + L⁻¹ • (K - h • u))‖ ≤ (L ^ 3)⁻¹ * L + 5 * L ^ (-255 / 128 : ℝ) := by
      rw [hSplit]
      exact (norm_add_le _ _).trans (add_le_add hError hSum)
    _ ≤ L ^ (-255 / 128 : ℝ) + 5 * L ^ (-255 / 128 : ℝ) := by
      rw [hErrorPower]
      exact add_le_add
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-2 : ℝ) ≤ -255 / 128)) le_rfl
    _ = 6 * L ^ (-255 / 128 : ℝ) := by ring
    _ ≤ L ^ (1 / 128 : ℝ) * L ^ (-255 / 128 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hLpos]; norm_num

end QG.Scalar.Fields
