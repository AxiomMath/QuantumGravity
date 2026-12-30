import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScale

/-! Dyadic scales and incident cuts on the moving meeting band. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false

/-- At the moving energy floor, the incident cut still fits inside each
meeting dyad's count ceiling, with one count to spare. -/
theorem opening_hit_scale (c : Constants) (j₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, L^(99/100:ℝ) ≤ d → d ≤ L → ∀ j,
      d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
      j₀ ≤ j ∧ L^(99/100:ℝ)/(8*c.mass) ≤ r j ∧ r j ≤ (8/c.mass)*L ∧
        16 ≤ ⌈L^4⌉₊ ∧ ⌈L^4⌉₊+1 ≤ ⌊(r j)^5⌋₊ ∧ ((r j)^10)⁻¹ ≤ (L^8)⁻¹ ∧
          L ≤ (r j)^2 := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hDen : 0 < 8*c.mass := by positivity
  let a := (8*c.mass)⁻¹
  have ha : 0 < a := inv_pos.mpr hDen
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_gt_atTop (r j₀/a),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 19/20)).eventually_ge_atTop (3/a^5),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 49/50)).eventually_ge_atTop (1/a^2)]
    with L hTwo hLate hLarge hSquareLarge
  intro d hdLo hdHi j hMeet
  have hOne : 1 ≤ L := one_le_two.trans hTwo
  have hL := zero_lt_one.trans_le hOne
  have hrLo : L^(99/100:ℝ)/(8*c.mass) ≤ r j :=
    (div_le_iff₀ hDen).mpr (by linarith only [hdLo, hMeet.1])
  have hLower : a * L^(99/100:ℝ) ≤ r j := by
    simpa only [a, div_eq_mul_inv, mul_comm] using hrLo
  have hrHi : r j ≤ (8/c.mass)*L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMass, mul_comm (r j)]
    linarith only [hdHi, hMeet.2]
  have hj : j₀ ≤ j := by
    by_contra! hTooEarly
    have hDyad : r j ≤ r j₀ := pow_le_pow_right₀ (by norm_num) hTooEarly.le
    exact ((div_lt_iff₀ ha).mp hLate).not_ge (by linarith only [hLower, hDyad])
  have hSixteen : 16 ≤ ⌈L^4⌉₊ := by
    have h16 : (16:ℝ) ≤ L^4 := by
      simpa only [show (2:ℝ)^4 = 16 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hTwo 4
    exact_mod_cast (h16.trans (Nat.le_ceil (L^4)))
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hOne
  have hPower : 3*L^4 ≤ (r j)^5 := calc
    _ ≤ (L^(19/20:ℝ)*a^5)*L^4 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (pow_pos ha 5)).mp hLarge) (pow_nonneg hL.le _)
    _ = a^5 * (L^(19/20:ℝ)*L^4) := by ring
    _ = (a*L^(99/100:ℝ))^5 := by
      rw [mul_pow, ← Real.rpow_natCast L 4, ← Real.rpow_add hL, ← Real.rpow_mul_natCast hL.le]
      congr 2
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hLower 5
  have hFloor : ⌈L^4⌉₊ + 1 ≤ ⌊(r j)^5⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    exact (show (⌈L^4⌉₊ : ℝ) + 1 ≤ 3*L^4 from
      by linarith only [hL4, Nat.ceil_lt_add_one (pow_nonneg hL.le 4)]).trans hPower
  have hInverse : ((r j)^10)⁻¹ ≤ (L^8)⁻¹ := by
    apply inv_anti₀ (pow_pos hL 8)
    have hFourth : L^4 ≤ (r j)^5 := le_trans (by linarith only [hL4]) hPower
    calc
      _ = (L^4)^2 := by ring
      _ ≤ ((r j)^5)^2 := pow_le_pow_left₀ (pow_nonneg hL.le 4) hFourth 2
      _ = _ := by ring
  have hSquare : L ≤ (r j)^2 := calc
    _ ≤ (L^(49/50:ℝ)*a^2)*L :=
      le_mul_of_one_le_left hL.le ((div_le_iff₀ (pow_pos ha 2)).mp hSquareLarge)
    _ = a^2 * (L^(49/50:ℝ)*L) := by ring
    _ = (a*L^(99/100:ℝ))^2 := calc
      _ = a^2 * (L^(49/50:ℝ)*L^(1:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [mul_pow, ← Real.rpow_add hL, ← Real.rpow_mul_natCast hL.le]
        congr 2
        norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hLower 2
  exact ⟨hj, hrLo, hrHi, hSixteen, hFloor, hInverse, hSquare⟩

end QG.Scalar.Dynamics.Einstein
