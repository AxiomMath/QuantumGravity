import QG.Scalar.Fields.Operators.Ladders
import QG.Oscillator.MatrixUnits

/-! The exact translated finite-mode count insertion in a Wick monomial. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Oscillator

variable {n : ℕ}

/-- The count is evaluated after the annihilation and before the two
creators. The mode labels can coincide. -/
def relativeEntry_countInsertionWeight (cap : ℕ) (i j k : Fin n) (a : Occupation n) : ℝ :=
  let b := a - step k
  if level b ≤ cap then
    Real.sqrt (a k) * Real.sqrt ((b j : ℝ) + 1) * Real.sqrt (((b + step j) i : ℝ) + 1)
  else 0

/-- The output occupation of the upward term when its annihilation is
nonzero. The spectator vector is passed through unchanged. -/
def relativeEntry_countInsertionDestination (i j k : Fin n) (a : Occupation n) : Occupation n :=
  a - step k + step j + step i

theorem relativeEntry_countInsertionDestination_inj (i j k : Fin n) :
    Set.InjOn (relativeEntry_countInsertionDestination i j k) {a | 0 < a k} := by
  intro a ha b hb he
  have hab : a - step k = b - step k := by
    exact add_right_cancel (add_right_cancel he)
  rw [← tsub_add_cancel_of_le (step_le ha), hab, tsub_add_cancel_of_le (step_le hb)]

/-- The extra ladder on the pair side costs `√(cap+2)` with the literal
translated-mode count cut still in its assigned position. -/
theorem relativeEntry_countInsertionWeight_cap (cap : ℕ) (i j k : Fin n) (a : Occupation n) :
    ‖relativeEntry_countInsertionWeight cap i j k a‖ ≤
      Real.sqrt (a k) * Real.sqrt (((a - step k) j : ℝ) + 1) * Real.sqrt ((cap : ℝ) + 2) := by
  let b := a - step k
  by_cases hb : level b ≤ cap
  · have hlast : (((b + step j) i : ℝ) + 1) ≤ (cap : ℝ) + 2 := by
      have hh := occupation_le_level (b + step j) i
      rw [level_add_step] at hh
      exact_mod_cast (show (b + step j) i + 1 ≤ cap + 2 by omega)
    rw [relativeEntry_countInsertionWeight, ite_eq_left hb, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlast) (by positivity)
  · rw [relativeEntry_countInsertionWeight, ite_eq_right hb, norm_zero]
    positivity

/-- The same insertion has the uncompressed count growth used on smooth
sector inputs, independently of the value of the cap. -/
theorem relativeEntry_countInsertionWeight_sector (cap : ℕ) (i j k : Fin n) (a : Occupation n) :
    ‖relativeEntry_countInsertionWeight cap i j k a‖ ≤ (Real.sqrt ((level a : ℝ) + 1))^3 := by
  let b := a - step k
  by_cases hk : 0 < a k
  · have hba : level b + 1 = level a := by
      rw [← level_add_step, tsub_add_cancel_of_le (step_le hk)]
    have h₂ : (b j : ℝ) + 1 ≤ (level a : ℝ) + 1 := by
      exact_mod_cast (show b j + 1 ≤ level a + 1 by
        have h := occupation_le_level b j
        omega)
    have h₃ : ((b + step j) i : ℝ) + 1 ≤ (level a : ℝ) + 1 := by
      exact_mod_cast (show (b + step j) i + 1 ≤ level a + 1 by
        have h := occupation_le_level (b + step j) i
        rw [level_add_step, hba] at h
        omega)
    have h₁ : (a k : ℝ) ≤ (level a : ℝ) + 1 := by
      exact_mod_cast (occupation_le_level a k).trans (Nat.le_succ (level a))
    by_cases hb : level b ≤ cap
    · rw [relativeEntry_countInsertionWeight, ite_eq_left hb, Real.norm_of_nonneg (by positivity), pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt h₃) (Real.sqrt_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [relativeEntry_countInsertionWeight, ite_eq_right hb, norm_zero]
      positivity
  · have hz : a k = 0 := Nat.eq_zero_of_not_pos hk
    simp only [relativeEntry_countInsertionWeight, hz, Nat.cast_zero, Real.sqrt_zero, zero_mul, ite_self, norm_zero]
    positivity

/-- A single translated Wick monomial acts on its physical occupation
column with the count multiplier still between the ladder steps. -/
def relativeEntry_countInsertionColumn {H : Hilbert} (T : Columns H (Occupation n))
    (cap : ℕ) (i j k : Fin n) (a : Occupation n) (v : T.rem.E) : H.E :=
  (relativeEntry_countInsertionWeight cap i j k a) •
    T.V (relativeEntry_countInsertionDestination i j k a) v

theorem relativeEntry_countInsertionColumn_norm {H : Hilbert} (T : Columns H (Occupation n))
    (cap : ℕ) (i j k : Fin n) (a : Occupation n) (v : T.rem.E) :
    ‖relativeEntry_countInsertionColumn T cap i j k a v‖ ≤
      (Real.sqrt ((level a : ℝ) + 1))^3 * ‖v‖ := by
  rw [relativeEntry_countInsertionColumn, norm_smul, LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_right (relativeEntry_countInsertionWeight_sector cap i j k a) (norm_nonneg _)

/-- Distinct incident occupations have orthogonal outputs even when the
active mode labels repeat, so the cap does not restrict the spectator. -/
theorem relativeEntry_countInsertionColumn_orthogonal {H : Hilbert} (T : Columns H (Occupation n))
    (cap : ℕ) (i j k : Fin n) {a b : Occupation n} (hab : a ≠ b) (v w : T.rem.E) :
    ⟪relativeEntry_countInsertionColumn T cap i j k a v,
      relativeEntry_countInsertionColumn T cap i j k b w⟫_ℂ = 0 := by
  by_cases ha : 0 < a k
  · by_cases hb : 0 < b k
    · have hd := fun h => hab (relativeEntry_countInsertionDestination_inj i j k ha hb h)
      simp only [relativeEntry_countInsertionColumn, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        T.orthogonal _ _ hd, mul_zero]
    · simp [relativeEntry_countInsertionColumn, relativeEntry_countInsertionWeight, Nat.eq_zero_of_not_pos hb]
  · simp [relativeEntry_countInsertionColumn, relativeEntry_countInsertionWeight, Nat.eq_zero_of_not_pos ha]

end QG.Scalar.Fields
