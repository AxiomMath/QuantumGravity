import QG.Scalar.Measurements.Stations.Pulses.StationMomentRankCost

open scoped BigOperators Classical Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α : Type} [Fintype α]

/-- Keep the entries strictly below the diagonal blocks specified by the row labels. -/
def stationRowLower (r : α → ℕ) (A : Matrix α α ℝ) : Matrix α α ℝ :=
  Matrix.of fun i j => if r j < r i then A i j else 0

open scoped Matrix.Norms.Frobenius in
private theorem stationRowLower_frobenius (r : α → ℕ) (A : Matrix α α ℝ) :
    stationHilbertSchmidt (stationRowLower r A) ≤ stationHilbertSchmidt A := by
  simp only [stationHilbertSchmidt, Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : r j < r i
  · simp [stationRowLower, h]
  · simpa [stationRowLower, h] using sq_nonneg ‖A i j‖

open scoped Matrix.Norms.L2Operator

private theorem stationRowLower_diagonal_le_one (d : α → ℝ) (hd : ∀ i, ‖d i‖ ≤ 1) :
    ‖Matrix.diagonal d‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hd

private theorem stationRowLower_sandwich (P A Q : Matrix α α ℝ) (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖P * A * Q‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖P * A‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖P * A‖ := mul_le_of_le_one_right (norm_nonneg _) hQ
    _ ≤ ‖P‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hP

/-- Each dyadic split costs at most one operator norm. -/
theorem stationRowLower_cost (r : α → ℕ) (A : Matrix α α ℝ)
    (k : ℕ) (hr : ∀ i, r i < 2^k) :
    ‖stationRowLower r A‖ ≤ (k:ℝ) * ‖A‖ ∧
    stationHilbertSchmidt (stationRowLower r A) ≤ stationHilbertSchmidt A := by
  refine ⟨?_, stationRowLower_frobenius r A⟩
  induction k generalizing r A with
  | zero =>
    have hzero (i : α) : r i = 0 := by simpa using hr i
    have hmat : stationRowLower r A = 0 := by
      ext i j
      simp [stationRowLower, hzero]
    simp [hmat]
  | succ k ih =>
    let r' (i : α) := if 2^k ≤ r i then r i - 2^k else r i
    let D : Matrix α α ℝ := Matrix.diagonal fun i => if 2^k ≤ r i then 1 else -1
    let P₁ : Matrix α α ℝ := Matrix.diagonal fun i => if 2^k ≤ r i then 1 else 0
    let P₀ : Matrix α α ℝ := Matrix.diagonal fun i => if 2^k ≤ r i then 0 else 1
    let B := (1/2 : ℝ) • (A + D * A * D)
    have hr' (i : α) : r' i < 2^k := by
      have hi := hr i
      rw [pow_succ] at hi
      by_cases h : 2^k ≤ r i
      · simp only [r', ite_eq_left h]
        omega
      · simpa [r', h] using Nat.lt_of_not_ge h
    have hD : ‖D‖ ≤ 1 :=
      stationRowLower_diagonal_le_one _ (fun _ => by split <;> simp)
    have hP₁ : ‖P₁‖ ≤ 1 :=
      stationRowLower_diagonal_le_one _ (fun _ => by split <;> simp)
    have hP₀ : ‖P₀‖ ≤ 1 :=
      stationRowLower_diagonal_le_one _ (fun _ => by split <;> simp)
    have hB : ‖B‖ ≤ ‖A‖ := by
      have hsum : ‖A + D * A * D‖ ≤ ‖A‖ + ‖A‖ :=
        (norm_add_le A (D * A * D)).trans
          (add_le_add le_rfl (stationRowLower_sandwich D A D hD hD))
      change ‖(1/2:ℝ) • (A + D * A * D)‖ ≤ ‖A‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
    have hsplit : stationRowLower r A = stationRowLower r' B + P₁ * A * P₀ := by
      ext i j
      simp only [stationRowLower, Matrix.of_apply, Matrix.add_apply, B, Matrix.smul_apply,
        smul_eq_mul, D, P₁, P₀, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : 2^k ≤ r i <;> by_cases hj : 2^k ≤ r j
      · have horder : r j - 2^k < r i - 2^k ↔ r j < r i := by omega
        by_cases h : r j < r i
        · simp [r', hi, hj, horder, h, ← two_mul]
        · simp [r', hi, hj, horder, h]
      · have h : r j < r i := by omega
        simp [r', hi, hj, h]
      · have h : ¬ r j < r i := by omega
        simp [r', hi, hj, h]
      · by_cases h : r j < r i
        · simp [r', hi, hj, h, ← two_mul]
        · simp [r', hi, hj, h]
    calc
      _ = ‖stationRowLower r' B + P₁ * A * P₀‖ := congrArg norm hsplit
      _ ≤ ‖stationRowLower r' B‖ + ‖P₁ * A * P₀‖ := norm_add_le _ _
      _ ≤ (k:ℝ) * ‖B‖ + ‖A‖ :=
        add_le_add (ih r' B hr') (stationRowLower_sandwich P₁ A P₀ hP₁ hP₀)
      _ ≤ (k:ℝ) * ‖A‖ + ‖A‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) le_rfl
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

end QG.Scalar.Measurements.Stations
