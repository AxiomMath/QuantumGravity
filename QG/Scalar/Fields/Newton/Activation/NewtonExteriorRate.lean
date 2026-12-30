import QG.Scalar.Fields.Newton.Activation.NewtonTaperPrice

/-! The exterior remainder rate on a shell comparable to the observation scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open Canonical.CellRegion

set_option autoImplicit false

/-- The exterior error absorbs the taper, width, and moment costs in a
positive power of the observation scale. -/
theorem newton_exterior_rate_at {A B K M D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ) (r N : ℝ),
      0 < r → L ≤ A * r → r ≤ B * L → Real.exp ((j : ℝ) ^ 4) ≤ r →
      0 ≤ N → N ≤ L ^ (1 / 1024 : ℝ) →
      ∀ ε : ℝ, 0 < ε → 1 + ε⁻¹ ≤ L ^ (1 / 4096 : ℝ) →
      (L ^ 9)⁻¹ + (D * (K * (1 + ε⁻¹) * newtonTaperPrice j ^ 2 *
        (1 + N) / r) + M * (1 + N) / r) ≤ L ^ (-1 + 1 / 512 : ℝ) := by
  let C := 1 + 2 * A * (D * K + M)
  have hPower := tendsto_rpow_atTop (by norm_num : 0 < (1 / 4096 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_taper_subpower hB (by norm_num : 0 < (1 / 4096 : ℝ)), hPower.eventually_ge_atTop C]
    with L hL hTaper hLarge
  intro j r N hr hAr hrB hj hN hNbound ε _ hWidth
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let p := L ^ (1 / 4096 : ℝ)
  have hpOne : 1 ≤ p := Real.one_le_rpow hL (by norm_num)
  have hNpower : N ≤ p ^ 4 := by
    refine hNbound.trans_eq ?_
    dsimp only [p]
    rw [← Real.rpow_mul_natCast hLpos.le]
    norm_num
  have hMoment : 1 + N ≤ 2 * p ^ 4 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hpOne) hNpower
  have hPrice := (hTaper j (hj.trans hrB)).1
  have hPriceNonneg : 0 ≤ newtonTaperPrice j := zero_le_one.trans (newton_taper_price j).1
  have hProfile : (1 + ε⁻¹) * newtonTaperPrice j ^ 2 ≤ p ^ 3 := calc
    _ ≤ p * p ^ 2 := mul_le_mul hWidth (pow_le_pow_left₀ hPriceNonneg hPrice 2)
      (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have hCoefficient : D * K * ((1 + ε⁻¹) * newtonTaperPrice j ^ 2) + M ≤
      (D * K + M) * p ^ 3 := calc
    _ ≤ D * K * p ^ 3 + M * p ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_left hProfile (mul_nonneg hD hK))
        (le_mul_of_one_le_right hM (one_le_pow₀ hpOne))
    _ = _ := by ring
  have hInverse : r⁻¹ ≤ A * L⁻¹ := by
    have hScale : L / A ≤ r := (div_le_iff₀ hA).mpr (by simpa only [mul_comm r A] using hAr)
    calc
      _ ≤ (L / A)⁻¹ := inv_anti₀ (div_pos hLpos hA) hScale
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  have hDecay : (L ^ 9)⁻¹ ≤ L⁻¹ * p ^ 7 := calc
    _ ≤ L⁻¹ := inv_anti₀ hLpos (by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1 : ℕ) ≤ 9))
    _ ≤ _ := le_mul_of_one_le_right (inv_nonneg.mpr hLpos.le) (one_le_pow₀ hpOne)
  have hCombined : D * (K * (1 + ε⁻¹) * newtonTaperPrice j ^ 2 *
      (1 + N) / r) + M * (1 + N) / r ≤ (2 * A * (D * K + M)) * (L⁻¹ * p ^ 7) := calc
    _ = (D * K * ((1 + ε⁻¹) * newtonTaperPrice j ^ 2) + M) *
        (1 + N) * r⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ ((D * K + M) * p ^ 3) * (2 * p ^ 4) * (A * L⁻¹) :=
      mul_le_mul (mul_le_mul hCoefficient hMoment (by positivity) (by positivity))
        hInverse (by positivity) (by positivity)
    _ = _ := by ring
  calc
    _ ≤ (L⁻¹ * p ^ 7) + (2 * A * (D * K + M)) * (L⁻¹ * p ^ 7) := add_le_add hDecay hCombined
    _ = C * (L⁻¹ * p ^ 7) := by dsimp only [C]; ring
    _ ≤ p * (L⁻¹ * p ^ 7) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = L⁻¹ * p ^ 8 := by ring
    _ = _ := by
      dsimp only [p]
      rw [← Real.rpow_mul_natCast hLpos.le, ← Real.rpow_neg_one, ← Real.rpow_add hLpos]
      norm_num

/-- The exterior rate at the original trial aperture. -/
theorem newton_exterior_rate {A B K M D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ) (r N : ℝ),
      0 < r → L ≤ A * r → r ≤ B * L → Real.exp ((j : ℝ) ^ 4) ≤ r →
      0 ≤ N → N ≤ L ^ (1 / 1024 : ℝ) →
      (L ^ 9)⁻¹ + (D * (K * (1 + (trialProfiles.epsilon j)⁻¹) * newtonTaperPrice j ^ 2 *
        (1 + N) / r) + M * (1 + N) / r) ≤ L ^ (-1 + 1 / 512 : ℝ) := by
  filter_upwards [newton_exterior_rate_at hA hB hK hM hD,
    newton_taper_subpower hB (by norm_num : 0 < (1 / 4096 : ℝ))] with L hRate hTaper
  intro j r N hr hAr hrB hj hN hNbound
  exact hRate j r N hr hAr hrB hj hN hNbound (trialProfiles.epsilon j)
    (trialProfiles.epsilon_pos j) (hTaper j (hj.trans hrB)).2

end QG.Scalar.Fields
