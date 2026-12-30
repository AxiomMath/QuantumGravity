import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries

/-! A polynomial matrix-unit defect and two damped inputs give a summable
matrix-unit comparison. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.OccupationSeries

open ScalarModel

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

/-- The coefficient exponent needed when the polynomial estimate and the
coefficient estimate are combined by a square root. -/
def matrixDampingOrder (ι : Type) [Fintype ι] (d : ℕ) : ℕ :=
  2 * d + 2 * (2 * Fintype.card ι + 2)

/-- A vector with weighted occupation coefficients supplies the required
inverse weight on each coefficient of the original vector. -/
theorem columnCoeff_norm_le_of_damped {D : Columns H (ι → ℕ)} {v z : H.E} {k : ℕ} {B : ℝ}
    (hz : ‖z‖ ≤ B)
    (hDamp : ∀ b, (D.V b).toContinuousLinearMap.adjoint z =
      wt b ^ k • (D.V b).toContinuousLinearMap.adjoint v) (b : ι → ℕ) :
    ‖(D.V b).toContinuousLinearMap.adjoint v‖ ≤ B / wt b ^ k := by
  let A := (D.V b).toContinuousLinearMap.adjoint
  have hA : ‖A‖ ≤ 1 := by
    unfold A
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (D.V b).norm_toContinuousLinearMap_le
  have hCoeff : ‖A z‖ ≤ B :=
    ((A.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hA)).trans hz
  change ‖(D.V b).toContinuousLinearMap.adjoint z‖ ≤ B at hCoeff
  rw [hDamp b, norm_smul, Real.norm_of_nonneg (pow_nonneg (wt_pos b).le _)] at hCoeff
  exact (le_div_iff₀ (pow_pos (wt_pos b) _)).mpr (by rwa [mul_comm])

omit [Fintype ι] in
private theorem matrixUnit_norm (D : Columns H (ι → ℕ)) (a b : ι → ℕ) (v : H.E) :
    ‖matrixUnit D a b v‖ = ‖(D.V b).toContinuousLinearMap.adjoint v‖ :=
  (D.V a).norm_map _

/-- The geometric mean of the matrix-unit defect and the damped coefficient
bound retains a summable inverse weight on the input address. -/
theorem matrixUnit_difference_le_decay (D' D : Columns H (ι → ℕ)) (U : Unitary H H) (v : H.E)
    (d : ℕ) {δ B K : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hK : 1 ≤ K) {a b : ι → ℕ}
    (hab : wt a ≤ K * wt b)
    (hMatrix : ‖matrixUnit D' a b (U v) - U (matrixUnit D a b v)‖ ≤ δ * wt a ^ d * wt b ^ d)
    (hLeft : ‖(D'.V b).toContinuousLinearMap.adjoint (U v)‖ ≤ B / wt b ^ matrixDampingOrder ι d)
    (hRight : ‖(D.V b).toContinuousLinearMap.adjoint v‖ ≤ B / wt b ^ matrixDampingOrder ι d) :
    ‖matrixUnit D' a b (U v) - U (matrixUnit D a b v)‖ ≤ Real.sqrt (2 * δ * B) * K ^ d * decay b := by
  let e := ‖matrixUnit D' a b (U v) - U (matrixUnit D a b v)‖
  have hK0 := zero_le_one.trans hK
  have hPoly : e ≤ δ * (K * wt b) ^ d * wt b ^ d := hMatrix.trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos a).le hab d) hδ) (pow_nonneg (wt_pos b).le _)
  have hDecay : e ≤ 2 * B / wt b ^ matrixDampingOrder ι d := by
    calc
      _ ≤ ‖matrixUnit D' a b (U v)‖ + ‖U (matrixUnit D a b v)‖ := norm_sub_le _ _
      _ ≤ B / wt b ^ matrixDampingOrder ι d + B / wt b ^ matrixDampingOrder ι d := by
        rw [U.norm_map, matrixUnit_norm, matrixUnit_norm]
        exact add_le_add hLeft hRight
      _ = _ := by rw [← add_div, two_mul]
  have hDecayK : e ≤ 2 * B / wt b ^ matrixDampingOrder ι d * K ^ d := hDecay.trans <|
    le_mul_of_one_le_right ((norm_nonneg _).trans hDecay) (one_le_pow₀ hK)
  let r := 2 * Fintype.card ι + 2
  have hPow : wt b ^ matrixDampingOrder ι d = (wt b ^ d) ^ 2 * (wt b ^ r) ^ 2 := by
    change wt b ^ (2 * d + 2 * r) = _
    rw [pow_add, Nat.mul_comm 2 d, Nat.mul_comm 2 r, pow_mul, pow_mul]
  change e ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hK0 _)) (decay_nonneg b))).mp
  calc
    e ^ 2 = e * e := sq e
    _ ≤ (δ * (K * wt b) ^ d * wt b ^ d) *
        (2 * B / wt b ^ matrixDampingOrder ι d * K ^ d) :=
      mul_le_mul hPoly hDecayK (norm_nonneg _) (mul_nonneg
        (mul_nonneg hδ (pow_nonneg (mul_nonneg hK0 (wt_pos b).le) _)) (pow_nonneg (wt_pos b).le _))
    _ = (Real.sqrt (2 * δ * B) * K ^ d * decay b) ^ 2 := by
      have hNonneg : 0 ≤ 2 * δ * B := by positivity
      change _ = (Real.sqrt (2 * δ * B) * K ^ d * (wt b ^ r)⁻¹) ^ 2
      rw [hPow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hNonneg]
      field_simp [(wt_pos b).ne']

end QG.Scalar.Measurements.Laboratory.OccupationSeries
