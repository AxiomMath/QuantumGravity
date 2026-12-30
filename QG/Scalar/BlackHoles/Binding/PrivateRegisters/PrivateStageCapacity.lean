import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStage
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateIndex

/-! The exact floored stage radix and a common working-box threshold for all positive stages up to the scale index. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateStageCapacity

open QG.Canonical.BindingRanges (scale)
open PrivateStage (radix radix_pos)
open PrivateRows (Full tag)

private theorem log_radix_ge {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (4*Real.pi - (k : ℝ)⁻¹) * (scale m)^2 - Real.log 2 ≤ Real.log (radix k m : ℝ) := by
  let y := (4*Real.pi - (k : ℝ)⁻¹) * (scale m)^2
  have hfloor : Real.exp y < (radix k m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hone : (1 : ℝ) ≤ radix k m := Nat.one_le_cast.mpr (radix_pos hk m)
  have hbound : Real.exp y ≤ 2 * (radix k m : ℝ) := by
    linarith only [hfloor, hone]
  have h := Real.log_le_log (Real.exp_pos y) hbound
  rw [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (Nat.cast_ne_zero.mpr (radix_pos hk m).ne')] at h
  exact sub_le_iff_le_add'.mpr h

/-- The normalized deficit of the exact stage radix includes at most the
logarithmic loss of rounding down by a factor of two. -/
theorem log_deficit_bounds {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    (k : ℝ)⁻¹ ≤ 4*Real.pi - Real.log (radix k m : ℝ) / (scale m)^2 ∧
    4*Real.pi - Real.log (radix k m : ℝ) / (scale m)^2 ≤
      (k : ℝ)⁻¹ + Real.log 2 / (scale m)^2 := by
  have hX : 0 < (scale m)^2 := sq_pos_of_pos (pow_pos (Nat.cast_pos.mpr hm) _)
  have hupper := (div_le_iff₀ hX).mpr (PrivateStage.log_radix_le hk m)
  have hlower : (4*Real.pi - (k : ℝ)⁻¹) - Real.log 2 / (scale m)^2 ≤
      Real.log (radix k m : ℝ) / (scale m)^2 := by
    apply (le_div_iff₀ hX).mpr
    rw [sub_mul, div_mul_cancel₀ _ hX.ne']
    exact log_radix_ge hk m
  exact ⟨by linarith only [hupper], by linarith only [hlower]⟩

/-- A single scale floor absorbs the harmonic count, the eight slots and
the vacuum for every stage from one through the scale index. -/
theorem uniform_boxD :
    ∃ first : ℕ, ∀ m : ℕ, first ≤ m →
      ∀ k : ℕ, 0 < k → k ≤ m → ∀ n d : ℕ, 0 < n → 0 < d →
        Real.log n + Real.log d ≤ (4*Real.pi - 3*(k : ℝ)⁻¹)*(scale m)^2 →
        let B := n*(8*d+1)
        (2 : ℝ)*B*(1 + Real.log B) ≤ radix k m := by
  refine ⟨5, ?_⟩
  intro m hm k hk hkm n d hn hd hlogs
  let X := (scale m)^2
  let B := n*(8*d+1)
  change (2 : ℝ)*B*(1 + Real.log B) ≤ radix k m
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hmOne : (1 : ℝ) ≤ m := by linarith only [hmR]
  have hX8 : X = (m : ℝ)^8 := by
    change ((m : ℝ)^4)^2 = _
    ring
  have hXOne : 1 ≤ X := by
    rw [hX8]
    exact one_le_pow₀ hmOne
  have hX : 0 < X := zero_lt_one.trans_le hXOne
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdOne : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hB : 0 < B := Nat.mul_pos hn (by omega)
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hBbound : (B : ℝ) ≤ (n : ℝ)*(9*(d : ℝ)) := by
    dsimp only [B]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [hdOne]) hnR.le
  have hblog : Real.log (B : ℝ) ≤ (4*Real.pi - 3*(k : ℝ)⁻¹)*X + Real.log 9 := by
    have h := Real.log_le_log hBR hBbound
    rw [Real.log_mul hnR.ne' (by positivity),
      Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) hdR.ne'] at h
    linarith only [h, hlogs]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog9 : Real.log 9 ≤ 8 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)]
  have hlog25 : Real.log 25 ≤ 24 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 by norm_num)]
  have harg : 0 < 1 + Real.log (B : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (Nat.one_le_cast.mpr hB))
  have harg_le : 1 + Real.log (B : ℝ) ≤ 25*X := by
    have hinv : 0 ≤ (3*(k : ℝ)⁻¹) * X := mul_nonneg (by positivity) hX.le
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hX.le
    linarith only [hblog, hlog9, hinv, hpi, hXOne]
  have hoverhead : Real.log (1 + Real.log (B : ℝ)) ≤ 24 + 8*(m : ℝ) := by
    have h := Real.log_le_log harg harg_le
    rw [Real.log_mul (by norm_num : (25 : ℝ) ≠ 0) hX.ne', hX8, Real.log_pow] at h
    norm_num at h
    have hlogm := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hmOne)
    linarith only [h, hlog25, hlogm]
  have hlogCost : Real.log ((2 : ℝ)*B*(1 + Real.log B)) ≤
      (4*Real.pi - 3*(k : ℝ)⁻¹)*X + (33 + 8*(m : ℝ)) := by
    rw [Real.log_mul (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hBR.ne') harg.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hBR.ne']
    linarith only [hblog, hlog2, hlog9, hoverhead]
  have hpoly : 34 + 8*(m : ℝ) ≤ 2*(m : ℝ)^7 := by
    have hsq : (25 : ℝ) ≤ (m : ℝ)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hmR 2
      norm_num at h
      exact h
    have hcube : 25 * (m : ℝ) ≤ (m : ℝ)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg m)]
    have hpower := pow_le_pow_right₀ hmOne (by decide : 3 ≤ 7)
    linarith only [hcube, hpower, hmOne]
  have hinvRoom : (m : ℝ)^7 ≤ (k : ℝ)⁻¹ * X := by
    rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hk), hX8]
    calc
      _ ≤ (m : ℝ)^7 * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) (by positivity)
      _ = _ := by ring
  have hmargin : (4*Real.pi - 3*(k : ℝ)⁻¹)*X + (33 + 8*(m : ℝ)) ≤
      (4*Real.pi - (k : ℝ)⁻¹)*X - Real.log 2 := by
    calc
      _ ≤ (4*Real.pi - 3*(k : ℝ)⁻¹)*X + (2*((k : ℝ)⁻¹ * X) - Real.log 2) := by
        linarith only [hlog2, hpoly, hinvRoom]
      _ = _ := by ring
  exact (Real.log_le_log_iff (mul_pos (mul_pos (by norm_num) hBR) harg)
    (Nat.cast_pos.mpr (radix_pos hk m))).mp
    (hlogCost.trans (hmargin.trans (log_radix_ge hk m)))

/-- Every prefix row is full at every slot, and the uniform index
permutation exchanges the two retained letters in that row. -/
theorem uniform_full_rows :
    ∃ first : ℕ, ∀ m : ℕ, first ≤ m →
      ∀ k : ℕ, (hk : 0 < k) → k ≤ m → ∀ n d : ℕ, 0 < n → 0 < d →
        Real.log n + Real.log d ≤ (4*Real.pi - 3*(k : ℝ)⁻¹)*(scale m)^2 →
        ∀ (σ : Fin 8) (β : ℕ), β < n →
          Full (radix k m) d σ β ∧ ∀ i j : Fin d,
            PrivateIndex.indexPermutation (radix_pos hk m) σ (Sum.inl (β,tag σ i),j) =
              (Sum.inl (β,tag σ j),i) := by
  obtain ⟨first, hfirst⟩ := uniform_boxD
  refine ⟨first, ?_⟩
  intro m hm k hk hkm n d hn hd hlogs σ β hβ
  have h : Full (radix k m) d σ β :=
    PrivateRows.full_of_boxD σ hβ (hfirst m hm k hk hkm n d hn hd hlogs)
  exact ⟨h, PrivateIndex.indexPermutation_row (radix_pos hk m) σ h⟩


end QG.Scalar.Binding.PrivateStageCapacity
