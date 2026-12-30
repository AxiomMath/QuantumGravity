import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining the radial vanishing and weighted decay of one signed column. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The radial vanishing bound covers radii below the cutoff. At and
above the cutoff its positive power cancels the radial weight. -/
theorem stationWardRadius (d m p : ℕ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ {s r q X ε : ℝ}, 2 ≤ s → 0 < r → 1 ≤ q → 0 ≤ X → 0 ≤ ε →
      X ≤ A * r * (1+s^2)^(m+1) →
      r^p * X ≤ q * (B * (s⁻¹)^(d+(d+2*(m+1))*p) + ε * (s⁻¹)^((d+2*(m+1))*p)) →
      X ≤ q * (C * (s⁻¹)^d + ε) := by
  let C := max (A * (2:ℝ)^(m+1)) B
  have hC : 0 ≤ C := hb.trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro s r q X ε hs hr hq hX hε hLinear hWeighted
  have hs₁ : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hInv : 0 < s⁻¹ := inv_pos.mpr hs₀
  let n := d+2*(m+1)
  let cutoff := (s⁻¹)^n
  have hCutoff : 0 < cutoff := pow_pos hInv _
  have hAtoC : A * (2:ℝ)^(m+1) ≤ C := le_max_left _ _
  have hBtoC : B ≤ C := le_max_right _ _
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  by_cases hNear : r ≤ cutoff
  · have hScale : 1+s^2 ≤ 2*s^2 := by
      calc
        _ ≤ s^2+s^2 := add_le_add (one_le_pow₀ hs₁) le_rfl
        _ = _ := by ring
    have hCancel : (s⁻¹)^(2*(m+1)) * (s^2)^(m+1) = 1 := by
      rw [← pow_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hs₀.ne')]
    have hNormalize : cutoff * (2*s^2)^(m+1) = (2:ℝ)^(m+1) * (s⁻¹)^d := by
      dsimp only [cutoff, n]
      rw [pow_add, mul_pow]
      calc
        _ = (2:ℝ)^(m+1) * (s⁻¹)^d * ((s⁻¹)^(2*(m+1)) * (s^2)^(m+1)) := by ring
        _ = _ := by rw [hCancel, mul_one]
    have hEnd : 0 ≤ C * (s⁻¹)^d + ε :=
      add_nonneg (mul_nonneg hC (pow_nonneg hInv.le _)) hε
    calc
      X ≤ A * r * (1+s^2)^(m+1) := hLinear
      _ = A * (r * (1+s^2)^(m+1)) := mul_assoc _ _ _
      _ ≤ A * (cutoff * (2*s^2)^(m+1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hNear (pow_le_pow_left₀ (by positivity) hScale _)
            (by positivity) hCutoff.le) ha
      _ = (A * (2:ℝ)^(m+1)) * (s⁻¹)^d := by rw [hNormalize, mul_assoc]
      _ ≤ C * (s⁻¹)^d := mul_le_mul_of_nonneg_right hAtoC (pow_nonneg hInv.le _)
      _ ≤ C * (s⁻¹)^d + ε := le_add_of_nonneg_right hε
      _ ≤ _ := le_mul_of_one_le_left hEnd hq
  · have hFar : cutoff ≤ r := (lt_of_not_ge hNear).le
    have hFactor : q * (B * (s⁻¹)^(d+n*p) + ε * (s⁻¹)^(n*p)) =
        cutoff^p * (q * (B * (s⁻¹)^d + ε)) := by
      rw [pow_add, pow_mul (s⁻¹) n p]
      dsimp only [cutoff]
      ring
    apply (mul_le_mul_iff_right₀ (pow_pos hCutoff p)).mp
    calc
      cutoff^p * X ≤ r^p * X :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCutoff.le hFar _) hX
      _ ≤ q * (B * (s⁻¹)^(d+n*p) + ε * (s⁻¹)^(n*p)) := hWeighted
      _ = cutoff^p * (q * (B * (s⁻¹)^d + ε)) := hFactor
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hBtoC (pow_nonneg hInv.le _)) le_rfl)
          hq₀) (pow_nonneg hCutoff.le _)

end QG.Scalar.Measurements.Stations
