import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

/-! The two orthogonal cubic rows of the compact grazing tensor. -/

noncomputable section
open WithLp
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1800000

def grazingUnitRadius (y : Space3) : Space3 := ‖y‖⁻¹ • y

def grazingAngularPart (y ξ : Space3) : Space3 :=
  ξ - ⟪grazingUnitRadius y, ξ⟫_ℝ • grazingUnitRadius y

def grazingCross (y ξ : Space3) : Space3 :=
  toLp 2 (fun i => ∑ j : Axis, Null.crossMatrix y i j * ξ j)

def grazingSymmetricProduct (v q : Space3) (i j : Axis) : ℝ :=
  v i * q j + q i * v j

def grazingMixedSymbol (y ξ : Space3) (i j : Axis) : ℝ :=
  (‖y‖⁻¹ * ‖grazingCross y ξ‖ ^ 2) *
    grazingSymmetricProduct (grazingUnitRadius y) (grazingCross y ξ) i j

def grazingTangentialSymbol (y ξ : Space3) (i j : Axis) : ℝ :=
  (‖y‖ * ⟪grazingUnitRadius y, ξ⟫_ℝ) *
    grazingSymmetricProduct (grazingAngularPart y ξ) (grazingCross y ξ) i j

def grazingCubicSymbol (y ξ : Space3) (i j : Axis) : ℂ :=
  Complex.I * ((grazingMixedSymbol y ξ i j : ℂ) - (grazingTangentialSymbol y ξ i j : ℂ))

def grazingFrobeniusSq (A : Axis → Axis → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

def grazingRealFrobeniusPair (A B : Axis → Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

theorem grazingInner_coords (v q : Space3) : ⟪v, q⟫_ℝ = ∑ i : Axis, v i * q i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]

theorem grazingCross_apply (y ξ : Space3) (i : Axis) :
    grazingCross y ξ i = ∑ j : Axis, Null.crossMatrix y i j * ξ j := rfl

theorem grazingCross_left (y ξ : Space3) : ⟪y, grazingCross y ξ⟫_ℝ = 0 := by
  rw [grazingInner_coords]
  simp [grazingCross_apply, Null.crossMatrix, Fin.sum_univ_three]
  ring

theorem grazingCross_right (y ξ : Space3) : ⟪ξ, grazingCross y ξ⟫_ℝ = 0 := by
  rw [grazingInner_coords]
  simp [grazingCross_apply, Null.crossMatrix, Fin.sum_univ_three]
  ring

private theorem grazingCross_norm_sq (y ξ : Space3) :
    ‖grazingCross y ξ‖ ^ 2 = ‖y‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪y, ξ⟫_ℝ ^ 2 := by
  rw [grazingInner_coords]
  simp [EuclideanSpace.real_norm_sq_eq, grazingCross_apply, Null.crossMatrix, Fin.sum_univ_three]
  ring

theorem grazingUnitRadius_norm {y : Space3} (hy : y ≠ 0) : ‖grazingUnitRadius y‖ = 1 := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [grazingUnitRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']

theorem grazingUnitRadius_scale {y : Space3} (hy : y ≠ 0) : ‖y‖ • grazingUnitRadius y = y := by
  rw [grazingUnitRadius, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

theorem grazingAngularPart_orthogonal {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    ⟪grazingUnitRadius y, grazingAngularPart y ξ⟫_ℝ = 0 := by
  rw [grazingAngularPart, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    grazingUnitRadius_norm hy, one_pow, mul_one, sub_self]

theorem grazingAngularPart_norm_sq {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    ‖grazingAngularPart y ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪grazingUnitRadius y, ξ⟫_ℝ ^ 2 := by
  unfold grazingAngularPart
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, grazingUnitRadius_norm hy, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm ξ (grazingUnitRadius y)]
  ring

theorem grazingCross_angular (y ξ : Space3) : ⟪grazingAngularPart y ξ, grazingCross y ξ⟫_ℝ = 0 := by
  simp [grazingAngularPart, grazingUnitRadius, inner_sub_left, real_inner_smul_left,
    grazingCross_left, grazingCross_right]

theorem grazingCross_unit (y ξ : Space3) : ⟪grazingUnitRadius y, grazingCross y ξ⟫_ℝ = 0 := by
  simp [grazingUnitRadius, real_inner_smul_left, grazingCross_left]

theorem grazingCross_norm_sq_angular {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    ‖grazingCross y ξ‖ ^ 2 = ‖y‖ ^ 2 * ‖grazingAngularPart y ξ‖ ^ 2 := by
  have hr := norm_ne_zero_iff.mpr hy
  rw [grazingCross_norm_sq, grazingAngularPart_norm_sq hy, grazingUnitRadius, real_inner_smul_left]
  field_simp [hr]

private theorem grazingRealFrobeniusPair_scale (a b : ℝ) (A B : Axis → Axis → ℝ) :
    grazingRealFrobeniusPair (fun i j => a * A i j) (fun i j => b * B i j) =
      a * b * grazingRealFrobeniusPair A B := by
  simp [grazingRealFrobeniusPair, Fin.sum_univ_three]
  ring

private theorem grazingRealFrobeniusPair_sym (p q u v : Space3) :
    grazingRealFrobeniusPair (grazingSymmetricProduct p q) (grazingSymmetricProduct u v) =
      2 * (⟪p,u⟫_ℝ * ⟪q,v⟫_ℝ + ⟪p,v⟫_ℝ * ⟪q,u⟫_ℝ) := by
  simp [grazingRealFrobeniusPair, grazingSymmetricProduct, grazingInner_coords, Fin.sum_univ_three]
  ring

theorem grazingMixedTangential_orthogonal {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    grazingRealFrobeniusPair (grazingMixedSymbol y ξ) (grazingTangentialSymbol y ξ) = 0 := by
  unfold grazingMixedSymbol grazingTangentialSymbol
  rw [grazingRealFrobeniusPair_scale, grazingRealFrobeniusPair_sym, grazingAngularPart_orthogonal hy ξ,
    grazingCross_unit]
  ring

private theorem cubicNorm_point (a b : ℝ) :
    ‖Complex.I * ((a : ℂ) - (b : ℂ))‖ ^ 2 = a * a + b * b - 2 * (a * b) := by
  rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  ring

private theorem grazingCubicFrobenius_split {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    grazingFrobeniusSq (grazingCubicSymbol y ξ) =
      grazingRealFrobeniusPair (grazingMixedSymbol y ξ) (grazingMixedSymbol y ξ) +
      grazingRealFrobeniusPair (grazingTangentialSymbol y ξ) (grazingTangentialSymbol y ξ) := by
  have h :=
    grazingMixedTangential_orthogonal hy ξ
  have he : grazingFrobeniusSq (grazingCubicSymbol y ξ) =
      grazingRealFrobeniusPair (grazingMixedSymbol y ξ) (grazingMixedSymbol y ξ) +
      grazingRealFrobeniusPair (grazingTangentialSymbol y ξ) (grazingTangentialSymbol y ξ) -
      2 * grazingRealFrobeniusPair (grazingMixedSymbol y ξ) (grazingTangentialSymbol y ξ) := by
    simp only [grazingFrobeniusSq, grazingCubicSymbol, grazingRealFrobeniusPair, cubicNorm_point]
    simp [Fin.sum_univ_three]
    ring
  rw [he, h, mul_zero, sub_zero]

/-- Exact squared Frobenius norm on the annulus, retaining the mixed
and tangential rows of the original cubic symbol. -/
theorem grazingCubicSymbol_frobenius_sq {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    grazingFrobeniusSq (grazingCubicSymbol y ξ) =
      2 * ‖y‖ ^ 4 * ‖ξ‖ ^ 2 * ‖grazingAngularPart y ξ‖ ^ 4 := by
  have hr := norm_ne_zero_iff.mpr hy
  rw [grazingCubicFrobenius_split hy]
  unfold grazingMixedSymbol grazingTangentialSymbol
  rw [grazingRealFrobeniusPair_scale, grazingRealFrobeniusPair_scale, grazingRealFrobeniusPair_sym, grazingRealFrobeniusPair_sym,
    grazingCross_unit, grazingCross_angular, real_inner_comm (grazingUnitRadius y) (grazingCross y ξ),
    grazingCross_unit, real_inner_comm (grazingAngularPart y ξ) (grazingCross y ξ), grazingCross_angular]
  simp only [real_inner_self_eq_norm_sq, grazingUnitRadius_norm hy, one_pow, one_mul, mul_zero, add_zero]
  rw [grazingCross_norm_sq_angular hy]
  have hA := grazingAngularPart_norm_sq hy ξ
  have hξ : ‖ξ‖ ^ 2 = ‖grazingAngularPart y ξ‖ ^ 2 + ⟪grazingUnitRadius y, ξ⟫_ℝ ^ 2 := by linarith
  rw [hξ]
  field_simp [hr]

/-- Annular lower bound with the grazing-angle quantity in the
prescribed radial coordinates. -/
theorem grazingCubicSymbol_annular_lower {y ξ : Space3} {R c β K w : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hβ : 0 < β) (hK : 0 < K) (hw : 0 ≤ w)
    (annulus : R ≤ ‖y‖) (carrier : c * K ≤ ‖ξ‖)
    (angle : β * w ≤ 1 - (⟪y, ξ⟫_ℝ / (‖y‖ * ‖ξ‖)) ^ 2) :
    2 * R ^ 4 * c ^ 6 * β ^ 2 * (K ^ 3 * w) ^ 2 ≤
      grazingFrobeniusSq (grazingCubicSymbol y ξ) := by
  have hy := norm_pos_iff.mp (hR.trans_le annulus)
  have hξ : 0 < ‖ξ‖ := (mul_pos hc hK).trans_le carrier
  have hCarrierSq : c ^ 2 * K ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) carrier 2
  have hAngular : c ^ 2 * K ^ 2 * (β * w) ≤ ‖grazingAngularPart y ξ‖ ^ 2 := by
    have hEq : ‖grazingAngularPart y ξ‖ ^ 2 =
        ‖ξ‖ ^ 2 * (1 - (⟪y, ξ⟫_ℝ / (‖y‖ * ‖ξ‖)) ^ 2) := by
      rw [grazingAngularPart_norm_sq hy, grazingUnitRadius, real_inner_smul_left]
      field_simp [norm_ne_zero_iff.mpr hy, hξ.ne']
    rw [hEq]
    exact mul_le_mul hCarrierSq angle (by positivity) (sq_nonneg _)
  rw [grazingCubicSymbol_frobenius_sq hy]
  calc
    _ = 2 * R ^ 4 * (c ^ 2 * K ^ 2) * (c ^ 2 * K ^ 2 * (β * w)) ^ 2 := by ring
    _ ≤ 2 * ‖y‖ ^ 4 * ‖ξ‖ ^ 2 * (‖grazingAngularPart y ξ‖ ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

private theorem grazingAngularPart_sub (y ξ ζ : Space3) :
    grazingAngularPart y (ξ - ζ) = grazingAngularPart y ξ - grazingAngularPart y ζ := by
  simp only [grazingAngularPart, inner_sub_right, sub_smul]
  abel

private theorem grazingAngularPart_norm_le {y : Space3} (hy : y ≠ 0) (ξ : Space3) :
    ‖grazingAngularPart y ξ‖ ≤ ‖ξ‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  rw [grazingAngularPart_norm_sq hy]
  exact sub_le_self _ (sq_nonneg _)

/-- Pointwise lower bound at every reciprocal site within the
prescribed `C K w` carrier ball. Both lower margins are inherited
from the central carrier at the same radial direction. -/
theorem grazingCubicSymbol_reciprocalCap_lower {y κ ξ : Space3} {R c α C K w : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) (hα : 0 ≤ α) (hK : 0 < K) (hw : 0 ≤ w)
    (annulus : R ≤ ‖y‖) (carrier : c * K ≤ ‖κ‖)
    (angle : α * K * Real.sqrt w ≤ ‖grazingAngularPart y κ‖)
    (offset : ‖ξ - κ‖ ≤ C * K * w) (smallCarrier : C * w ≤ c / 2)
    (smallAngle : C * Real.sqrt w ≤ α / 2) :
    2 * R ^ 4 * (c / 2) ^ 2 * (α / 2) ^ 4 * (K ^ 3 * w) ^ 2 ≤
      grazingFrobeniusSq (grazingCubicSymbol y ξ) := by
  have hy := norm_pos_iff.mp (hR.trans_le annulus)
  have hdist : ‖κ - ξ‖ ≤ C * K * w := by
    rwa [norm_sub_rev]
  have hδc : C * K * w ≤ c / 2 * K := by
    calc
      _ = (C * w) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right smallCarrier hK.le
  have hδt : C * K * w ≤ α / 2 * K * Real.sqrt w := by
    have h := mul_le_mul_of_nonneg_left smallAngle (mul_nonneg hK.le (Real.sqrt_nonneg w))
    calc
      _ = C * K * Real.sqrt w ^ 2 := by rw [Real.sq_sqrt hw]
      _ = K * Real.sqrt w * (C * Real.sqrt w) := by ring
      _ ≤ K * Real.sqrt w * (α / 2) := h
      _ = _ := by ring
  have hκ' := norm_add_le (κ - ξ) ξ
  rw [sub_add_cancel] at hκ'
  have hCarrier : c / 2 * K ≤ ‖ξ‖ := by linarith
  have hθ := norm_add_le (grazingAngularPart y κ - grazingAngularPart y ξ) (grazingAngularPart y ξ)
  rw [sub_add_cancel, ← grazingAngularPart_sub] at hθ
  have hLip := grazingAngularPart_norm_le hy (κ - ξ)
  have hAngle : α / 2 * K * Real.sqrt w ≤ ‖grazingAngularPart y ξ‖ := by
    linarith
  rw [grazingCubicSymbol_frobenius_sq hy]
  calc
    _ = 2 * R ^ 4 * (c / 2 * K) ^ 2 * (α / 2 * K * Real.sqrt w) ^ 4 := by
      rw [← Real.sq_sqrt hw]
      rw [Real.sqrt_sq (Real.sqrt_nonneg w)]
      ring
    _ ≤ _ := by gcongr


end QG.Scalar.Laboratory.NativePilotAdmission
