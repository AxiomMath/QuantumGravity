import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleFactor

/-! The occupied middle factors sum to the three ordinary creators. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Oscillator Fields

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ}

/-- The three capped ordinary creators act in the order `l, j, i`. The
two earlier creations use the spare slots in the common cap. -/
theorem slowThreeCreator_apply (T : Columns H (Occupation d)) (M : ℕ) (i j l : Fin d)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ M) :
    relativeEntry_countMiddle T (M+2) i (fun _ => 1)
      (relativeEntry_countMiddle T (M+2) j (fun _ => 1)
        (relativeEntry_countMiddle T (M+2) l (fun _ => 1) (T.V a w))) =
      (slowThreeCreatorWeight i j l a : ℂ) • T.V (a + step l + step j + step i) w := by
  have h₀ : level a ≤ M+2 := by omega
  have h₁ : level (a + step l) ≤ M+2 := by rw [level_add_step]; omega
  have h₂ : level (a + step l + step j) ≤ M+2 := by simp only [level_add_step]; omega
  simp only [relativeEntry_countMiddle_apply, ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂,
    one_mul, map_smul, smul_smul, ← Complex.ofReal_mul, slowThreeCreatorWeight, mul_assoc]

/-- A particular removal contributes the share `a q / level a` of the
occupied three-creator column. The formula is zero on an empty mode. -/
theorem slowMiddle_read_mode (T : Columns H (Occupation d)) (k M : ℕ) (i q j l : Fin d)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ M) :
    relativeEntry_countMiddle T (M+2) i (fun _ => 1)
      (slowMiddle T k M q j l ((relativeEntry_countMiddle T M q (fun _ => 1)).adjoint (T.V a w))) =
      Complex.ofReal ((a q : ℝ) / (level a : ℝ) * slowMultiplier k M (level a)) •
        ((slowThreeCreatorWeight i j l a : ℂ) • T.V (a + step l + step j + step i) w) := by
  rw [slowMiddle_remove_apply T M q a w ha]
  by_cases hq : 0 < a q
  · let b := a - step q
    have hAdd : b + step q = a := tsub_add_cancel_of_le (step_le hq)
    have hLevel : level b + 1 = level a := (level_add_step b q).symm.trans (congrArg level hAdd)
    have hCap : level b + 1 ≤ M := hLevel.trans_le ha
    have hOuter : level (a + step l + step j) ≤ M+2 := by
      simp only [level_add_step]
      omega
    rw [ite_eq_left hq]
    change relativeEntry_countMiddle T (M+2) i (fun _ => 1)
      (slowMiddle T k M q j l ((Real.sqrt (a q : ℝ) : ℂ) • T.V b w)) = _
    simp only [map_smul, slowMiddle_apply, ite_eq_left hCap, hAdd,
      relativeEntry_countMiddle_apply, ite_eq_left hOuter, one_mul, smul_smul,
      ← Complex.ofReal_mul]
    rw [slowMiddleWeight_restore_mul k M i q j l a hq]
  · have hZero : a q = 0 := Nat.eq_zero_of_not_pos hq
    rw [ite_eq_right hq]
    simp only [map_zero, hZero, Nat.cast_zero, zero_div, zero_mul, Complex.ofReal_zero, zero_smul]

/-- Summing over the mode of the removal yields the original weighted
three-creator column. The zero occupation is included. -/
theorem slowMiddle_read_sum (T : Columns H (Occupation d)) (k M : ℕ) (i j l : Fin d)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ M) :
    (∑ q : Fin d, relativeEntry_countMiddle T (M+2) i (fun _ => 1)
      (slowMiddle T k M q j l ((relativeEntry_countMiddle T M q (fun _ => 1)).adjoint (T.V a w)))) =
      (slowMultiplier k M (level a) : ℂ) •
        relativeEntry_countMiddle T (M+2) i (fun _ => 1)
          (relativeEntry_countMiddle T (M+2) j (fun _ => 1)
            (relativeEntry_countMiddle T (M+2) l (fun _ => 1) (T.V a w))) := by
  simp only [slowMiddle_read_mode T k M i _ j l a w ha, slowThreeCreator_apply T M i j l a w ha]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  have hTotal : (∑ q : Fin d, (a q : ℝ) / (level a : ℝ) * slowMultiplier k M (level a)) =
      slowMultiplier k M (level a) := by
    by_cases h : level a = 0
    · simp only [h, slowMultiplier_zero, mul_zero, Finset.sum_const_zero]
    · rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum]
      change (level a : ℝ) / (level a : ℝ) * _ = _
      rw [div_self (Nat.cast_ne_zero.mpr h), one_mul]
  rw [hTotal]

end QG.Scalar.Integration.RegisteredSplitting
