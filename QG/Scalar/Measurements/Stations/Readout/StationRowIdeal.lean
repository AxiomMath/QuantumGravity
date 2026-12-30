import QG.Scalar.Measurements.Stations.Pulses.StationMomentRankCost

noncomputable section

open scoped BigOperators Classical Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open scoped Matrix.Norms.Frobenius in
private theorem stationHilbertSchmidt_nonneg (A : Matrix α β ℝ) :
    0 ≤ stationHilbertSchmidt A :=
  norm_nonneg A

open scoped Matrix.Norms.Frobenius in
private theorem stationHilbertSchmidt_sq_columns (A : Matrix α β ℝ) :
    stationHilbertSchmidt A ^ 2 = ∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  simp only [stationHilbertSchmidt, Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_comm]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

open scoped Matrix.Norms.Frobenius in
private theorem stationHilbertSchmidt_transpose (A : Matrix α β ℝ) :
    stationHilbertSchmidt Aᵀ = stationHilbertSchmidt A :=
  Matrix.frobenius_norm_transpose A

open scoped Matrix.Norms.L2Operator

private theorem stationRowIdeal_left (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    stationHilbertSchmidt (A * B) ≤ ‖A‖ * stationHilbertSchmidt B := by
  apply (sq_le_sq₀ (stationHilbertSchmidt_nonneg _)
    (mul_nonneg (norm_nonneg _) (stationHilbertSchmidt_nonneg _))).mp
  rw [stationHilbertSchmidt_sq_columns, mul_pow, stationHilbertSchmidt_sq_columns B,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow, Matrix.col_mul_eq_mulVec_col]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (B.col j)))

/-- A Hilbert–Schmidt factor can occur on either side of a rectangular matrix product. -/
theorem stationRowIdeal (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    stationHilbertSchmidt (A * B) ≤ ‖A‖ * stationHilbertSchmidt B ∧
    stationHilbertSchmidt (A * B) ≤ stationHilbertSchmidt A * ‖B‖ := by
  refine ⟨stationRowIdeal_left A B, ?_⟩
  have hnorm : ‖Bᵀ‖ = ‖B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  calc
    _ = stationHilbertSchmidt (Bᵀ * Aᵀ) := by
      rw [← Matrix.transpose_mul, stationHilbertSchmidt_transpose]
    _ ≤ ‖Bᵀ‖ * stationHilbertSchmidt Aᵀ := stationRowIdeal_left Bᵀ Aᵀ
    _ = _ := by rw [hnorm, stationHilbertSchmidt_transpose, mul_comm]

/-- Column Cauchy–Schwarz bounds the Euclidean operator norm by the Hilbert–Schmidt norm. -/
theorem stationRowOp (A : Matrix α β ℝ) : ‖A‖ ≤ stationHilbertSchmidt A := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (stationHilbertSchmidt_nonneg _)
  intro x
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ stationHilbertSchmidt A * ‖x‖
  have hcolumns : WithLp.toLp 2 (A *ᵥ x.ofLp) =
      ∑ j, x j • WithLp.toLp 2 (A.col j) := by
    have hmul : A *ᵥ x.ofLp = ∑ j, x j • A.col j := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, mul_comm]
    rw [hmul, WithLp.toLp_sum]
    simp only [WithLp.toLp_smul]
  rw [hcolumns]
  calc
    _ ≤ ∑ j, ‖x j • WithLp.toLp 2 (A.col j)‖ := norm_sum_le _ _
    _ = ∑ j, ‖WithLp.toLp 2 (A.col j)‖ * ‖x j‖ := by simp only [norm_smul, mul_comm]
    _ ≤ Real.sqrt (∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2) *
        Real.sqrt (∑ j, ‖x j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [← stationHilbertSchmidt_sq_columns, ← PiLp.norm_sq_eq_of_L2,
        Real.sqrt_sq (stationHilbertSchmidt_nonneg _), Real.sqrt_sq (norm_nonneg _)]

end QG.Scalar.Measurements.Stations
