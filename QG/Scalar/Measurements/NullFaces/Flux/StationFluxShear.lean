import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut

/-! Agreement of the radiative read with the original polar and odd shear coordinates. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel
open QG.ScalarModel.Null hiding Diamond tangentBlock rawEven
open QG.Canonical.Null (Diamond tangentBlock rawEven)
open QG.Scalar.Barriers (modes dot3_comm)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

private theorem stationFlux_tensorAngular_pos (j : ModeIndex) (hj : j.type ≠ .scalar) :
    0 < angular j * (angular j - 2) := by
  have h : (2 : ℝ) ≤ j.degree := by exact_mod_cast j.high hj
  have ha : 2 < angular j := by
    unfold angular
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
  exact mul_pos (by linarith) (sub_pos.mpr ha)

private theorem stationFlux_tensor_normalization (a : ℝ) (ha : 0 < a * (a-2)) :
    Real.sqrt (2 / (a * (a-2))) * (a * (a-2)) = c.kappa * polarA c a := by
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) ha.le)
    (mul_nonneg (QG.Geometry.kappa_pos c).le (Real.sqrt_nonneg _))).mp
  simp only [mul_pow]
  rw [Real.sq_sqrt (div_nonneg (by norm_num) ha.le),
    QG.Geometry.kappa_sq, Real.sq_sqrt (div_nonneg ha.le (QG.Geometry.gamma_pos c).le)]
  field_simp [ha.ne', (QG.Geometry.gamma_pos c).ne']

private theorem stationFlux_dot3_smul_right (p : ℝ) (A B : Mat3) :
    dot3 A (p • B) = p * dot3 A B := by
  rw [dot3_comm A, QG.Geometry.dot3_scale, dot3_comm B A]

/-- The scalar branch is the scalar coordinate of the original raw even read. -/
theorem stationFluxMode_eq_rawEven_scalar (D : Diamond e b z) (v : Source)
    {j : ModeIndex} (hj : j.type = .scalar) (r : ℝ) :
    stationFluxMode D v j r = (rawEven D modes v j r) 1 := by
  simp [stationFluxMode, rawEven, hj]

/-- The polar branch is the tensor coordinate of the original raw even read. -/
theorem stationFluxMode_eq_rawEven_polar (D : Diamond e b z) (v : Source)
    {j : ModeIndex} (hj : j.type = .polar) {r : ℝ} (hr : r ≠ 0) :
    stationFluxMode D v j r = (rawEven D modes v j r) 0 := by
  have hNot : j.type ≠ .scalar := by simp [hj]
  let a := angular j
  let X := ∫ n : Angle, dot3 (tangentBlock D v.1 (0,r) n.val) (sphereHess (modes.atMode j) n.val) ∂solid
  have ha : 0 < a * (a-2) := stationFlux_tensorAngular_pos j hNot
  simp only [stationFluxMode, readTensor, tensorHarmonic, hj, ite_true,
    stationFlux_dot3_smul_right, integral_const_mul, rawEven, Matrix.cons_val_zero]
  change Real.sqrt (2 / (a * (a-2))) * X / (c.kappa * r) =
    polarA c a * r * (X / (r^2 * a * (a-2)))
  have hNorm := stationFlux_tensor_normalization (c := c) a ha
  have hFactor : Real.sqrt (2 / (a * (a-2))) =
      c.kappa * polarA c a / (a * (a-2)) := (eq_div_iff ha.ne').mpr hNorm
  rw [hFactor]
  have ha₁ : a ≠ 0 := fun h => ha.ne' (by rw [h,zero_mul])
  have ha₂ : a - 2 ≠ 0 := fun h => ha.ne' (by rw [h,mul_zero])
  field_simp [ha₁,ha₂,hr,(QG.Geometry.kappa_pos c).ne']

/-- The (h_2) coefficient appearing inside the original odd invariant. -/
def stationFluxOddH2 (D : Diamond e b z) (v : Metric4) (j : ModeIndex) (a : QuotientPoint) : ℝ :=
  (∫ n : Angle, dot3 (tangentBlock D v a n.val) (oddHarmonic (modes.atMode j) n.val) ∂solid) /
    (2 * angular j * (angular j - 2))

private theorem stationFlux_odd_tensorHarmonic {j : ModeIndex} (hj : j.type = .odd) (n : Space3) :
    tensorHarmonic modes j n =
      (-Real.sqrt (2 / (angular j * (angular j - 2))) / 2) • oddHarmonic (modes.atMode j) n := by
  have hNot : j.type ≠ .polar := by simp [hj]
  simp only [tensorHarmonic, oddHarmonic, hNot, ite_false, neg_mul, transpose_neg, ← neg_add, smul_neg,
    smul_smul, div_eq_mul_inv, neg_mul, neg_smul, neg_neg]

/-- The odd branch uses the negative sign of the original odd harmonic
and the factor (1/r) on the original (h_2) coefficient. -/
theorem stationFluxMode_eq_oddH2 (D : Diamond e b z) (v : Source)
    {j : ModeIndex} (hj : j.type = .odd) {r : ℝ} (hr : r ≠ 0) :
    stationFluxMode D v j r = -polarA c (angular j) * stationFluxOddH2 D v.1 j (0,r) / r := by
  have hNot : j.type ≠ .scalar := by simp [hj]
  let a := angular j
  let X := ∫ n : Angle, dot3 (tangentBlock D v.1 (0,r) n.val) (oddHarmonic (modes.atMode j) n.val) ∂solid
  have ha : 0 < a * (a-2) := stationFlux_tensorAngular_pos j hNot
  simp only [stationFluxMode, hNot, ite_false, readTensor, stationFlux_odd_tensorHarmonic hj,
    stationFlux_dot3_smul_right, integral_const_mul, stationFluxOddH2]
  change (-Real.sqrt (2 / (a * (a-2))) / 2) * X / (c.kappa * r) =
    -polarA c a * (X / (2 * a * (a-2))) / r
  have hFactor : Real.sqrt (2 / (a * (a-2))) =
      c.kappa * polarA c a / (a * (a-2)) :=
    (eq_div_iff ha.ne').mpr (stationFlux_tensor_normalization (c := c) a ha)
  rw [hFactor]
  have ha₁ : a ≠ 0 := fun h => ha.ne' (by rw [h,zero_mul])
  have ha₂ : a - 2 ≠ 0 := fun h => ha.ne' (by rw [h,mul_zero])
  field_simp [ha₁,ha₂,hr,(QG.Geometry.kappa_pos c).ne']

end QG.Scalar.Laboratory
