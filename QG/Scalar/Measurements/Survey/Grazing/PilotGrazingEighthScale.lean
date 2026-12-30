import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSharpScale

/-! Absorb eighth-order inverse errors at the common grazing scale. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG

set_option autoImplicit false

theorem pilotGrazingEighthScale (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ B ≥ (1:ℝ), ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, 1 ≤ t N ∧ (N:ℝ) = (t N)^32 ∧
      3*((t N)⁻¹)^284 ≤ ((N:ℝ)⁻¹)^8 ∧
      ∀ i : Fin 6, 2 ≤ i.val →
        let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
        (t N)^36 ≤ l ∧ l ≤ B*(t N)^36 ∧
        L*(l⁻¹)^8 + 2*((N:ℝ)⁻¹)^9 ≤ 3*((t N)⁻¹)^284 := by
  obtain ⟨B, hB, t, ht, hSharp⟩ := pilotGrazingSharpScale κ hκ
  refine ⟨B, hB, t, ht, fun L => ?_⟩
  filter_upwards [hSharp (0:ℝ), ht.eventually_ge_atTop (max 3 L)] with N hN hT
  obtain ⟨ht₁, hPower, _, hSites⟩ := hN
  let s := t N
  let r := s⁻¹
  have hs₀ : 0 < s := zero_lt_one.trans_le ht₁
  have hr₀ : 0 ≤ r := inv_nonneg.mpr hs₀.le
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ ht₁
  have hrThree : 3 * r ≤ 1 := calc
    _ ≤ s * r := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hT) hr₀
    _ = _ := mul_inv_cancel₀ hs₀.ne'
  have hL : L ≤ s^4 := calc
    _ ≤ s := (le_max_right _ _).trans hT
    _ = s^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
  have hNative (d : ℕ) : ((N:ℝ)⁻¹)^d = r^(32*d) := by
    change ((N:ℝ)⁻¹)^d = ((t N)⁻¹)^(32*d)
    rw [hPower, ← inv_pow, ← pow_mul]
  refine ⟨ht₁, hPower, ?_, ?_⟩
  · rw [hNative]
    change 3 * r^284 ≤ r^256
    calc
      _ ≤ 3 * r^257 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr₀ hr₁ (by decide)) (by norm_num)
      _ = r^256 * (3 * r) := by rw [show (257 : ℕ) = 256+1 by decide, pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hr₀ _) hrThree
  intro i hi l
  obtain ⟨hLo, hHi, _⟩ := hSites i hi
  refine ⟨hLo, hHi, ?_⟩
  have hsPow : 0 < s^36 := pow_pos hs₀ _
  have hl₀ : 0 < l := hsPow.trans_le hLo
  have hInv : (l⁻¹)^8 ≤ r^288 := calc
    _ ≤ ((s^36)⁻¹)^8 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hl₀.le) (inv_anti₀ hsPow hLo) _
    _ = _ := by
      change ((s^36)⁻¹)^8 = (s⁻¹)^288
      rw [← inv_pow, ← pow_mul]
  have hCancel : s^4 * r^4 = 1 := by
    change s^4 * (s⁻¹)^4 = 1
    rw [← mul_pow, mul_inv_cancel₀ hs₀.ne', one_pow]
  have hLeading : L * (l⁻¹)^8 ≤ r^284 := calc
    _ ≤ s^4 * (l⁻¹)^8 :=
      mul_le_mul_of_nonneg_right hL (pow_nonneg (inv_nonneg.mpr hl₀.le) _)
    _ ≤ s^4 * r^288 := mul_le_mul_of_nonneg_left hInv (pow_nonneg hs₀.le _)
    _ = _ := by
      rw [show (288 : ℕ) = 4+284 by decide, pow_add, ← mul_assoc, hCancel, one_mul]
  rw [hNative]
  change L * (l⁻¹)^8 + 2 * r^288 ≤ 3 * r^284
  calc
    _ ≤ r^284 + 2 * r^284 := add_le_add hLeading
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁ (by decide)) (by norm_num))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
