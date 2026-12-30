import QG.Scalar.Laboratory.Controls.LabFrameOccupation
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! Separation of whole labelled selectors by their highest required momentum leg. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private labelBand_high from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

private theorem labelCarrier_mono : Monotone carrier := by
  intro j k hjk
  have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
  delta carrier
  exact Real.rpow_le_rpow (by positivity) (add_le_add_left h _) (by norm_num)

private theorem labelCarrier_pow (j : ℕ) :
    carrier j ^ (500 : ℕ) = (j : ℝ) + Real.sqrt 2 := by
  delta carrier
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem labelCarrier_step (j : ℕ) :
    1 / (500 * ((j : ℝ) + 3)) ≤ carrier (j + 1) - carrier j := by
  let x := carrier (j + 1)
  let y := carrier j
  have hx : 1 ≤ x := QG.Scalar.Laboratory.one_le_carrier (j + 1)
  have hy : 1 ≤ y := QG.Scalar.Laboratory.one_le_carrier j
  have hxy : y ≤ x := labelCarrier_mono (Nat.le_succ j)
  have hPower : x ^ (500 : ℕ) - y ^ (500 : ℕ) = 1 := by
    change carrier (j + 1) ^ (500 : ℕ) - carrier j ^ (500 : ℕ) = 1
    rw [labelCarrier_pow, labelCarrier_pow, Nat.cast_add, Nat.cast_one]
    ring
  have hSqrt : Real.sqrt 2 ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  have hPowerLe : x ^ (499 : ℕ) ≤ (j : ℝ) + 3 := by
    calc
      x ^ (499 : ℕ) ≤ x ^ (500 : ℕ) := pow_le_pow_right₀ hx (by decide)
      _ = (j + 1 : ℕ) + Real.sqrt 2 := labelCarrier_pow (j + 1)
      _ ≤ (j : ℝ) + 3 := by push_cast; linarith only [hSqrt]
  have hDiff := abs_pow_sub_pow_le x y 500
  rw [hPower, abs_one, abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_of_nonneg (zero_le_one.trans hx), abs_of_nonneg (zero_le_one.trans hy), max_eq_left hxy] at hDiff
  change (1 : ℝ) ≤ (x - y) * 500 * x ^ (499 : ℕ) at hDiff
  change (1 : ℝ) / (500 * ((j : ℝ) + 3)) ≤ x - y
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 ≤ (x - y) * 500 * x ^ (499 : ℕ) := hDiff
    _ ≤ (x - y) * 500 * ((j : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hPowerLe (mul_nonneg (sub_nonneg.mpr hxy) (by norm_num))
    _ = (x - y) * (500 * ((j : ℝ) + 3)) := mul_assoc _ _ _

private theorem labelWidth_le_gap {j k : ℕ} (hj : 10 ≤ j) (hjk : j < k) :
    (j : ℝ) ^ (-3 : ℤ) + (k : ℝ) ^ (-3 : ℤ) ≤ 139 * (carrier k - carrier j) := by
  have hjR : (10 : ℝ) ≤ j := by exact_mod_cast hj
  have hjPos : 0 < (j : ℝ) := by linarith only [hjR]
  have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
  have hWidth : (k : ℝ) ^ (-3 : ℤ) ≤ (j : ℝ) ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_neg]
    change ((k : ℝ) ^ (3 : ℕ))⁻¹ ≤ ((j : ℝ) ^ (3 : ℕ))⁻¹
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hjPos _) (pow_le_pow_left₀ hjPos.le hjkR _)
  have hCube : 100 * (j : ℝ) ≤ (j : ℝ) ^ (3 : ℕ) := by
    have hSq : 100 ≤ (j : ℝ) ^ (2 : ℕ) := by
      simpa only [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hjR 2
    simpa only [← pow_succ] using mul_le_mul_of_nonneg_right hSq hjPos.le
  calc
    (j : ℝ) ^ (-3 : ℤ) + (k : ℝ) ^ (-3 : ℤ) ≤ (j : ℝ) ^ (-3 : ℤ) + (j : ℝ) ^ (-3 : ℤ) :=
      add_le_add_right hWidth _
    _ = 2 / (j : ℝ) ^ (3 : ℕ) := by
      rw [zpow_neg]
      change ((j : ℝ) ^ (3 : ℕ))⁻¹ + ((j : ℝ) ^ (3 : ℕ))⁻¹ = _
      ring
    _ ≤ 139 / (500 * ((j : ℝ) + 3)) := by
      apply (div_le_div_iff₀ (pow_pos hjPos _) (by positivity)).2
      nlinarith only [hjR, hCube]
    _ = 139 * (1 / (500 * ((j : ℝ) + 3))) := by ring
    _ ≤ 139 * (carrier (j + 1) - carrier j) :=
      mul_le_mul_of_nonneg_left (labelCarrier_step j) (by norm_num)
    _ ≤ 139 * (carrier k - carrier j) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (labelCarrier_mono hjk) _) (by norm_num)

private theorem labelMultiplier_disjoint_of_lt {c : Constants} {j k m : ℕ}
    (hj : 10 ≤ j) (hjk : j < k) (q : Shell m) (a : Spins m)
    (hJ : multiplier c j q a) (hK : multiplier c k q a) : False := by
  obtain ⟨e, he, _, hLow, _⟩ := hJ
  obtain ⟨b, hb, _⟩ := hK
  have hLast := hb (39 : Fin 40)
  have hLarge : 1 < c.length * ‖q (b (39 : Fin 40))‖ :=
    labelBand_high (by omega) hLast
  have hMem : b (39 : Fin 40) ∈ Set.range e := by
    by_contra h
    exact (not_lt_of_ge hLarge.le) (hLow _ h)
  obtain ⟨i, hi⟩ := hMem
  have hSmall := (abs_lt.mp (he i)).2
  change c.length * ‖q (e i)‖ - bandSlot j i < (j : ℝ) ^ (-3 : ℤ) at hSmall
  rw [hi] at hSmall
  have hMax : bandSlot j i ≤ 139 * carrier j := by
    delta bandSlot
    have hiVal : (i.val : ℝ) ≤ 39 := by exact_mod_cast (show i.val ≤ 39 by omega)
    exact mul_le_mul_of_nonneg_right (by linarith only [hiVal]) (zero_le_one.trans (QG.Scalar.Laboratory.one_le_carrier j))
  have hSlot : bandSlot k (39 : Fin 40) = 139 * carrier k := by
    delta bandSlot
    rw [show (39 : Fin 40).val = 39 from rfl]
    norm_num
  rw [hSlot] at hLast
  change |c.length * ‖q (b (39 : Fin 40))‖ - 139 * carrier k| < (k : ℝ) ^ (-3 : ℤ) at hLast
  linarith only [(abs_lt.mp hLast).1, hSmall, hMax, labelWidth_le_gap hj hjk]

/-- Two distinct selectors from the tail of the dyadic family annihilate one another. -/
theorem eventually_selector_disjoint (c : Constants) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, j ≠ k → ∀ (x : Realized c) (D : Labels x j) (E : Labels x k),
      D.U * E.U = 0 := by
  refine ⟨10, fun j hj k hk hjk x D E => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change D.U (E.U v) = 0
  apply (labelSectors x).zero_of_wave
  intro m
  filter_upwards [D.selects m (E.U v), E.selects m v] with q hD hE
  funext a
  change x.F.wave m (D.U (E.U v)) q a = 0
  rw [hD a, hE a]
  by_cases hJ : multiplier c j q a
  · have hK : ¬ multiplier c k q a := by
      intro hK
      rcases lt_or_gt_of_ne hjk with h | h
      · exact labelMultiplier_disjoint_of_lt hj h q a hJ hK
      · exact labelMultiplier_disjoint_of_lt hk h q a hK hJ
    simp only [hJ, hK, ite_true, ite_false]
  · simp only [hJ, ite_false]

end QG.Scalar.Measurements.Laboratory
