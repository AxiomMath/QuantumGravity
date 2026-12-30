import Mathlib.Algebra.Order.Field.Power
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform separation from angular eigenvalues outside a prescribed degree annulus. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The normalized gap from the angular eigenvalue stays positive below the
lower cutoff and above the upper cutoff, uniformly in the resolution. -/
theorem stationAngularGap {c C d D : ℝ} (hd : 0 < d) (hD : 0 < D)
    (hlo : 2 * d ^ 2 < c) (hhi : C < D ^ 2) :
    ∃ δ > (0 : ℝ), ∀ {N s : ℝ}, 0 < N → c ≤ s → s ≤ C → ∀ j : ℕ,
      (j : ℝ) < d * N ∨ D * N < (j : ℝ) →
      δ ≤ |(N / (N + j)) ^ 2 * s - ((j : ℝ) * (j + 1)) / (N + j) ^ 2| := by
  let lower := (c - 2 * d ^ 2) / (1 + d) ^ 2
  let upper := (1 - max C 0 / D ^ 2) / (1 + 1 / D) ^ 2
  have hLowerDen : 0 < 1 + d := by positivity
  have hUpperDen : 0 < 1 + 1 / D := by positivity
  have hUpperNum : 0 < 1 - max C 0 / D ^ 2 := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (sq_pos_of_pos hD)).mpr
      (by simpa only [one_mul] using max_lt hhi (sq_pos_of_pos hD))
  have hLower : 0 < lower := div_pos (sub_pos.mpr hlo) (sq_pos_of_pos hLowerDen)
  have hUpper : 0 < upper := div_pos hUpperNum (sq_pos_of_pos hUpperDen)
  refine ⟨min lower upper, lt_min hLower hUpper, ?_⟩
  intro N s hN hcs hsC j hj
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hDen : 0 < N + (j : ℝ) := add_pos_of_pos_of_nonneg hN hj₀
  have hRatio (a b x : ℝ) (hb : 0 < b) : a / b ^ 2 * (b * x) ^ 2 = a * x ^ 2 := by
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hb).ne']
  rw [div_pow, div_mul_eq_mul_div₀, ← sub_div]
  rcases hj with hBelow | hAbove
  · have hSmall : (N + (j : ℝ)) ^ 2 ≤ ((1 + d) * N) ^ 2 :=
      pow_le_pow_left₀ hDen.le (by linarith only [hBelow]) 2
    have hEigen : (j : ℝ) * (j + 1) ≤ 2 * (j : ℝ) ^ 2 := by
      cases j with
      | zero => norm_num
      | succ j =>
        have hj₁ : (1 : ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
        nlinarith only [mul_nonneg (sub_nonneg.mpr hj₁) hj₀]
    have hJ : (j : ℝ) ^ 2 ≤ (d * N) ^ 2 := pow_le_pow_left₀ hj₀ hBelow.le 2
    have hNum : (c - 2 * d ^ 2) * N ^ 2 ≤ N ^ 2 * s - (j : ℝ) * (j + 1) := by
      linarith only [mul_le_mul_of_nonneg_left hcs (sq_nonneg N), hEigen, hJ]
    have hBound : lower * (N + (j : ℝ)) ^ 2 ≤ N ^ 2 * s - (j : ℝ) * (j + 1) := calc
      _ ≤ lower * (((1 + d) * N) ^ 2) := mul_le_mul_of_nonneg_left hSmall hLower.le
      _ = _ := hRatio _ _ _ hLowerDen
      _ ≤ _ := hNum
    exact (min_le_left _ _).trans
      (((le_div_iff₀ (sq_pos_of_pos hDen)).mpr hBound).trans (le_abs_self _))
  · have hScaled : N ≤ (j : ℝ) / D :=
      (le_div_iff₀ hD).mpr (by simpa only [mul_comm N D] using hAbove.le)
    have hLarge : (N + (j : ℝ)) ^ 2 ≤ ((1 + 1 / D) * (j : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ hDen.le _ 2
      calc
        _ ≤ (j : ℝ) / D + j := add_le_add hScaled le_rfl
        _ = _ := by ring
    have hWeight : N ^ 2 * s ≤ (max C 0 / D ^ 2) * (j : ℝ) ^ 2 := calc
      _ ≤ N ^ 2 * max C 0 :=
        mul_le_mul_of_nonneg_left (hsC.trans (le_max_left _ _)) (sq_nonneg N)
      _ ≤ ((j : ℝ) / D) ^ 2 * max C 0 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN.le hScaled 2) (le_max_right _ _)
      _ = _ := by rw [div_pow]; ring
    have hNum : (1 - max C 0 / D ^ 2) * (j : ℝ) ^ 2 ≤ (j : ℝ) * (j + 1) - N ^ 2 * s := by
      linarith only [hWeight, hj₀]
    have hBound : upper * (N + (j : ℝ)) ^ 2 ≤ (j : ℝ) * (j + 1) - N ^ 2 * s := calc
      _ ≤ upper * (((1 + 1 / D) * (j : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hLarge hUpper.le
      _ = _ := hRatio _ _ _ hUpperDen
      _ ≤ _ := hNum
    refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
    rw [← neg_div, neg_sub]
    exact (le_div_iff₀ (sq_pos_of_pos hDen)).mpr hBound

end QG.Scalar.Measurements.Stations
