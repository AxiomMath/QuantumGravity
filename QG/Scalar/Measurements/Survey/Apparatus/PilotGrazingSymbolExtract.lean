import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol

/-! Identify the cubic symbol with the exact checked Cartesian
operator. The lower-order parameter and the spatial-envelope
derivative parameter vanish in this symbol, so each derivative is
multiplication by its original radian momentum. -/

noncomputable section
open scoped ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

open private TensorExpression TensorExpression.eval physicalCoordinate phaseDerivative
  axisSum angularCurl shiftedAngularLaplacian radialFlux compactTensorExpression
  unitRadial angularProjection angularProjection_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 1600000

private abbrev ComplexTest := 𝓢(Space3, ℂ)

private def symbolValue {n : ℕ} (e : TensorExpression n) (b : ComplexTest) (y ξ x : Space3) : ℂ :=
  TensorExpression.eval physicalCoordinate (fun q => q.1.2.2.2.2) phaseDerivative
    (fun q => b q.2) e ((y, 0, ξ, 0, 0), x)

private theorem symbol_input (b : ComplexTest) (y ξ x : Space3) :
    symbolValue TensorExpression.input b y ξ x = b x := rfl

private theorem symbol_add {n : ℕ} (e f : TensorExpression n) (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (TensorExpression.add e f) b y ξ x = symbolValue e b y ξ x + symbolValue f b y ξ x := rfl

private theorem symbol_coefficient {n : ℕ} (e : TensorExpression n) (a : Space3 → ℝ) (ha : ContDiff ℝ ∞ a)
    (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (TensorExpression.coefficient a ha e) b y ξ x =
      (a y : ℂ) * symbolValue e b y ξ x := by
  simp [symbolValue, TensorExpression.eval, physicalCoordinate]

private theorem symbol_partial {n : ℕ} (e : TensorExpression n) (i : Axis) (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (TensorExpression.differentiate i e) b y ξ x =
      (Complex.I * (ξ i : ℂ)) * symbolValue e b y ξ x := by
  simp [symbolValue, TensorExpression.eval, phaseDerivative]

private theorem symbol_lift {n : ℕ} (e : TensorExpression n) (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (TensorExpression.lift e) b y ξ x = 0 := by simp [symbolValue, TensorExpression.eval]

private theorem symbol_axisSum {n : ℕ} (e : Axis → TensorExpression n) (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (axisSum e) b y ξ x = ∑ i : Axis, symbolValue (e i) b y ξ x := by
  simp [axisSum, symbol_add, Fin.sum_univ_three, add_assoc]

private theorem symbol_angularCurl {n : ℕ} (e : TensorExpression n) (i : Axis)
    (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (angularCurl i e) b y ξ x = (Complex.I * (grazingCross y ξ i : ℂ)) * symbolValue e b y ξ x := by
  simp [angularCurl, symbol_axisSum, symbol_coefficient, symbol_partial, grazingCross_apply, Fin.sum_univ_three]
  ring

private theorem symbol_shiftedAngularLaplacian (b : ComplexTest) (y ξ x : Space3) :
    symbolValue (shiftedAngularLaplacian TensorExpression.input) b y ξ x =
      (‖grazingCross y ξ‖ ^ 2 : ℝ) * b x := by
  have h (i : Axis) : (Complex.I * (grazingCross y ξ i : ℂ)) *
      ((Complex.I * (grazingCross y ξ i : ℂ)) * b x) =
      -((grazingCross y ξ i : ℂ) ^ 2 * b x) := by
    calc
      _ = Complex.I ^ 2 * ((grazingCross y ξ i : ℂ) ^ 2 * b x) := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp only [shiftedAngularLaplacian, symbol_add, symbol_coefficient, symbol_axisSum, symbol_angularCurl,
    symbol_input, h, symbol_lift, mul_zero, add_zero, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three]
  ring

private theorem angularProjection_apply_sum (χ : ContDiffBump (0 : Space3))
    {y : Space3} (hy : χ.rOut ≤ ‖y‖) (q : Space3) (i : Axis) :
    (∑ a : Axis, angularProjection χ i a y * q a) =
      q i - grazingUnitRadius y i * ⟪grazingUnitRadius y, q⟫_ℝ := by
  have hn (j : Axis) : unitRadial χ y j = grazingUnitRadius y j := by
    simp [unitRadial, grazingRadius_eq_norm χ hy, grazingUnitRadius, div_eq_mul_inv, mul_comm]
  simp only [angularProjection, hn, grazingInner_coords, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, mul_assoc, ← Finset.mul_sum]
  simp

private theorem symbol_radialFlux (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (hne : y ≠ 0) (b : ComplexTest) (ξ x : Space3) :
    symbolValue (radialFlux χ TensorExpression.input) b y ξ x =
      (Complex.I * ((‖y‖ ^ 2 * ⟪grazingUnitRadius y, ξ⟫_ℝ : ℝ) : ℂ)) * b x := by
  have hρ : ⟪y, ξ⟫_ℝ = ‖y‖ * ⟪grazingUnitRadius y, ξ⟫_ℝ := by
    conv_lhs => rw [← grazingUnitRadius_scale hne]
    rw [real_inner_smul_left]
  have hCoeff : ‖y‖ ^ 2 * ⟪grazingUnitRadius y, ξ⟫_ℝ = ‖y‖ * ⟪y, ξ⟫_ℝ := by
    rw [hρ]
    ring
  rw [hCoeff, grazingInner_coords]
  simp only [radialFlux, symbol_add, symbol_coefficient, symbol_lift, mul_zero, zero_add,
    symbol_axisSum, symbol_partial, symbol_input, grazingRadius_eq_norm χ hy]
  simp [Fin.sum_univ_three]
  ring

private theorem projected_sym (A B U V : Axis → ℂ) :
    (∑ a : Axis, ∑ b : Axis, A a * B b * (U a * V b + V a * U b)) =
      (∑ a : Axis, A a * U a) * (∑ b : Axis, B b * V b) +
        (∑ a : Axis, A a * V a) * (∑ b : Axis, B b * U b) := by
  simp [Fin.sum_univ_three]
  ring

private theorem projected_carrier (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (ξ : Space3) (i : Axis) :
    (∑ a : Axis, (angularProjection χ i a y : ℂ) * (ξ a : ℂ)) =
      (grazingAngularPart y ξ i : ℂ) := by
  norm_cast
  rw [angularProjection_apply_sum χ hy]
  simp [grazingAngularPart, mul_comm]

private theorem projected_cross (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (ξ : Space3) (i : Axis) :
    (∑ a : Axis, (angularProjection χ i a y : ℂ) * (grazingCross y ξ a : ℂ)) =
      (grazingCross y ξ i : ℂ) := by
  norm_cast
  rw [angularProjection_apply_sum χ hy, grazingCross_unit, mul_zero, sub_zero]

private theorem symbol_tangential (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (hne : y ≠ 0) (b : ComplexTest) (ξ x : Space3) (i j : Axis) :
    symbolValue (axisSum fun a => axisSum fun d =>
      TensorExpression.coefficient (fun x => angularProjection χ i a x * angularProjection χ j d x)
        ((angularProjection_smooth χ i a).mul (angularProjection_smooth χ j d))
        (TensorExpression.add
          (TensorExpression.differentiate a (angularCurl d (radialFlux χ TensorExpression.input)))
          (TensorExpression.differentiate d (angularCurl a (radialFlux χ TensorExpression.input))))) b y ξ x =
      -(Complex.I * ((‖y‖ ^ 2 * ⟪grazingUnitRadius y, ξ⟫_ℝ : ℝ) : ℂ) * b x) *
        (grazingSymmetricProduct (grazingAngularPart y ξ) (grazingCross y ξ) i j : ℂ) := by
  simp only [symbol_axisSum, symbol_coefficient, symbol_add, symbol_partial, symbol_angularCurl,
    symbol_radialFlux χ hy hne, Complex.ofReal_mul]
  let C : ℂ := ((‖y‖ ^ 2 : ℝ) : ℂ) * (⟪grazingUnitRadius y, ξ⟫_ℝ : ℂ)
  let A (a : Axis) : ℂ := angularProjection χ i a y
  let B (a : Axis) : ℂ := angularProjection χ j a y
  let U (a : Axis) : ℂ := ξ a
  let G (a : Axis) : ℂ := grazingCross y ξ a
  change (∑ a : Axis, ∑ d : Axis, A a * B d *
      ((Complex.I * U a) * ((Complex.I * G d) * (Complex.I * C * b x)) +
        (Complex.I * U d) * ((Complex.I * G a) * (Complex.I * C * b x)))) = _
  have h (a d : Axis) :
      (Complex.I * U a) * ((Complex.I * G d) * (Complex.I * C * b x)) +
        (Complex.I * U d) * ((Complex.I * G a) * (Complex.I * C * b x)) =
      -(Complex.I * C * b x) * (U a * G d + G a * U d) := by
    calc
      _ = Complex.I ^ 2 * (Complex.I * C * b x) * (U a * G d + G a * U d) := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp_rw [h, (show ∀ a d : Axis, A a * B d *
    (-(Complex.I * C * b x) * (U a * G d + G a * U d)) =
    -(Complex.I * C * b x) * (A a * B d * (U a * G d + G a * U d)) by intros; ring),
    ← Finset.mul_sum]
  rw [projected_sym]
  dsimp only [A, B, U, G, C]
  rw [projected_cross χ hy ξ i, projected_cross χ hy ξ j,
    projected_carrier χ hy ξ i, projected_carrier χ hy ξ j]
  simp only [grazingSymmetricProduct, Complex.ofReal_add, Complex.ofReal_mul]

/-- At zero envelope derivative and lower order parameters, the
actual compact tensor acts by its cubic symbol times the amplitude.
The point may be anywhere on the fixed positive-radius annulus. -/
theorem grazingCubicSymbol_extract (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (b : ComplexTest) (ξ x : Space3) (i j : Axis) :
    grazingTensorEnvelopeValue χ i j b ((y, 0, ξ, 0, 0), x) =
      grazingCubicSymbol y ξ i j * b x := by
  have hr : 0 < ‖y‖ := χ.rOut_pos.trans_le hy
  have hn (j : Axis) : unitRadial χ y j = grazingUnitRadius y j := by
    simp [unitRadial, grazingRadius_eq_norm χ hy, grazingUnitRadius, div_eq_mul_inv, mul_comm]
  change symbolValue (compactTensorExpression χ i j) b y ξ x = _
  unfold compactTensorExpression
  rw [symbol_coefficient, symbol_add, symbol_tangential χ hy (norm_pos_iff.mp hr)]
  simp only [symbol_add, symbol_coefficient, symbol_angularCurl, symbol_shiftedAngularLaplacian,
    grazingRadius_eq_norm χ hy, hn, grazingCubicSymbol, grazingMixedSymbol, grazingTangentialSymbol,
    grazingSymmetricProduct, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

/-- In the unit-bump part of the cube, the original Cartesian operator
has the exact squared Frobenius symbol computed from the two rows. -/
theorem grazingCubicSymbol_on_unit_bump (χ : ContDiffBump (0 : Space3)) {y : Space3}
    (hy : χ.rOut ≤ ‖y‖) (b : ComplexTest) (ξ x : Space3) (hb : b x = 1) :
    grazingFrobeniusSq (fun i j => grazingTensorEnvelopeValue χ i j b ((y, 0, ξ, 0, 0), x)) =
      2 * ‖y‖ ^ 4 * ‖ξ‖ ^ 2 * ‖grazingAngularPart y ξ‖ ^ 4 := by
  have he : (fun i j => grazingTensorEnvelopeValue χ i j b ((y, 0, ξ, 0, 0), x)) =
      grazingCubicSymbol y ξ := by
    funext i j
    rw [grazingCubicSymbol_extract χ hy b ξ x i j, hb, mul_one]
  rw [he]
  exact grazingCubicSymbol_frobenius_sq (norm_pos_iff.mp (χ.rOut_pos.trans_le hy)) ξ


end QG.Scalar.Laboratory.NativePilotAdmission
