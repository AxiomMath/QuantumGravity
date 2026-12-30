import QG.Geometry.Constraints.Momentum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Real-space size and first derivatives of the candidate Green matrix
for the Euclidean longitudinal operator. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

def longitudinalGreen (i j : Axis) (x : Space3) : ℝ :=
  ((7 * kr i j) * ‖x‖ ^ (-1 : ℝ) + x i * x j * ‖x‖ ^ (-3 : ℝ)) / (32 * Real.pi)

private theorem radialPower_differentiableAt (p : ℝ) {x : Space3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Space3 => ‖y‖ ^ p) x :=
  ((Real.hasDerivAt_rpow_const (p := p) (.inl (norm_ne_zero_iff.mpr hx))).differentiableAt).comp x
    ((contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 norm x).differentiableAt one_ne_zero)

private theorem partialD_coord (i k : Axis) (x : Space3) :
    partialD (fun y => y i) k x = kr i k := by
  change fderiv ℝ (EuclideanSpace.proj i : Space3 → ℝ) x (axis k) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, EuclideanSpace.proj, kr]

private theorem partialD_radialPower (p : ℝ) (i : Axis) {x : Space3} (hx : x ≠ 0) :
    partialD (fun y : Space3 => ‖y‖ ^ p) i x = p * x i * ‖x‖ ^ (p - 2) := by
  have hr := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  have hd := hr.rpow_const (p := p) (.inl (norm_ne_zero_iff.mpr hx))
  rw [partialD, hd.fderiv]
  have hNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hPow : ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNorm]
    congr 1
    ring
  simp only [smul_apply, smul_eq_mul]
  have haxis : (innerSL ℝ x) (axis i) = x i := by
    simp [axis, EuclideanSpace.inner_single_right]
  simp only [haxis]
  calc
    _ = p * x i * (‖x‖ ^ (p - 1) * ‖x‖⁻¹) := by
      field_simp [hNorm.ne']
      ring
    _ = _ := by rw [hPow]

def longitudinalGreenGradient (i j k : Axis) (x : Space3) : ℝ :=
  (-7 * kr i j * x k * ‖x‖ ^ (-3 : ℝ) +
    (kr i k * x j + x i * kr j k) * ‖x‖ ^ (-3 : ℝ) -
    3 * (x i * x j * x k) * ‖x‖ ^ (-5 : ℝ)) / (32 * Real.pi)

theorem longitudinalGreen_partialD (i j k : Axis) {x : Space3} (hx : x ≠ 0) :
    partialD (longitudinalGreen i j) k x = longitudinalGreenGradient i j k x := by
  unfold longitudinalGreenGradient
  have hCoord (l : Axis) : DifferentiableAt ℝ (fun y : Space3 => y l) x :=
    (EuclideanSpace.proj l : Space3 →L[ℝ] ℝ).differentiableAt
  have h₁ := (radialPower_differentiableAt (-1) hx).const_mul (7 * kr i j)
  have h₂ : DifferentiableAt ℝ (fun y : Space3 => y i * y j * ‖y‖ ^ (-3 : ℝ)) x :=
    ((hCoord i).mul (hCoord j)).mul (radialPower_differentiableAt (-3) hx)
  have he : longitudinalGreen i j = fun y =>
      (32 * Real.pi)⁻¹ * ((7 * kr i j) * ‖y‖ ^ (-1 : ℝ) + y i * y j * ‖y‖ ^ (-3 : ℝ)) := by
    funext y
    unfold longitudinalGreen
    rw [div_eq_mul_inv, mul_comm]
  rw [he, partialD_scale]
  dsimp only
  have hd :
      partialD (fun y => (7 * kr i j) * ‖y‖ ^ (-1 : ℝ) + y i * y j * ‖y‖ ^ (-3 : ℝ)) k x =
        partialD (fun y => (7 * kr i j) * ‖y‖ ^ (-1 : ℝ)) k x +
          partialD (fun y => y i * y j * ‖y‖ ^ (-3 : ℝ)) k x := by
    rw [partialD, fderiv_fun_add h₁ h₂, add_apply]
    rfl
  have hp : DifferentiableAt ℝ (fun y : Space3 => y i * y j) x := (hCoord i).mul (hCoord j)
  rw [hd, partialD_mul hp
    (radialPower_differentiableAt (-3) hx), partialD_mul (hCoord i) (hCoord j)]
  simp only [partialD_scale, partialD_coord, partialD_radialPower _ _ hx, div_eq_mul_inv]
  norm_num
  ring

theorem longitudinalGreen_measurable (i j : Axis) : Measurable (longitudinalGreen i j) := by
  unfold longitudinalGreen
  fun_prop

theorem longitudinalGreenGradient_measurable (i j k : Axis) :
    Measurable (longitudinalGreenGradient i j k) := by
  unfold longitudinalGreenGradient
  fun_prop

private theorem norm_kr_le_one (i j : Axis) : ‖kr i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [kr, h]

theorem norm_longitudinalGreen_le (i j : Axis) (x : Space3) :
    ‖longitudinalGreen i j x‖ ≤ (8 / (32 * Real.pi)) * ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp [longitudinalGreen, Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (-3 : ℝ) ≠ 0), PiLp.zero_apply]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hc (k : Axis) : ‖x k‖ ≤ r := PiLp.norm_apply_le _ _
  have h₁ : ‖(7 * kr i j) * r ^ (-1 : ℝ)‖ ≤ 7 * r⁻¹ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (7 : ℝ)), Real.rpow_neg_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (norm_kr_le_one _ _))
      (inv_nonneg.mpr hr.le)
  have h₂ : ‖x i * x j * r ^ (-3 : ℝ)‖ ≤ r⁻¹ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc
      _ ≤ r * r * r ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul (hc i) (hc j) (norm_nonneg _) hr.le) (Real.rpow_nonneg hr.le _)
      _ = r⁻¹ := by
        rw [← pow_two, ← Real.rpow_two r, ← Real.rpow_add hr]
        norm_num [Real.rpow_neg_one]
  change ‖((7 * kr i j) * r ^ (-1 : ℝ) + x i * x j * r ^ (-3 : ℝ)) / (32 * Real.pi)‖ ≤ _
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 32 * Real.pi)]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)).trans_eq
    (by change (7 * r⁻¹ + r⁻¹) / (32 * Real.pi) = _; ring)

theorem norm_longitudinalGreenGradient_le (i j k : Axis) (x : Space3) :
    ‖longitudinalGreenGradient i j k x‖ ≤ (12 / (32 * Real.pi)) * (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp [longitudinalGreenGradient, PiLp.zero_apply]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hc (l : Axis) : ‖x l‖ ≤ r := PiLp.norm_apply_le _ _
  have hPow (n : ℕ) : r ^ n * r ^ (-(n : ℝ) - 2) = (r ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    have he : (n : ℝ) + (-(n : ℝ) - 2) = -2 := by ring
    rw [he, Real.rpow_neg hr.le, Real.rpow_two]
  have hp₁ : r * r ^ (-3 : ℝ) = (r ^ 2)⁻¹ := by
    simpa only [Nat.cast_one, pow_one, show (-(1 : ℝ) - 2) = -3 by norm_num] using hPow 1
  have hp₃ : r ^ 3 * r ^ (-5 : ℝ) = (r ^ 2)⁻¹ := by
    simpa only [Nat.cast_ofNat, show (-(3 : ℝ) - 2) = -5 by norm_num] using hPow 3
  have h₁ : ‖-7 * kr i j * x k * r ^ (-3 : ℝ)‖ ≤ 7 * (r ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : 0 ≤ (7 : ℝ)),
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc
      _ ≤ 7 * r * r ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_of_le_one_right (by norm_num) (norm_kr_le_one _ _)) (hc k)
          (norm_nonneg _) (by norm_num)) (Real.rpow_nonneg hr.le _)
      _ = _ := by rw [mul_assoc, hp₁]
  have h₂ : ‖(kr i k * x j + x i * kr j k) * r ^ (-3 : ℝ)‖ ≤ 2 * (r ^ 2)⁻¹ := by
    have h₂₁ : ‖kr i k * x j‖ ≤ r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_kr_le_one _ _)).trans (hc j)
    have h₂₂ : ‖x i * kr j k‖ ≤ r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_kr_le_one _ _)).trans (hc i)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), ← hp₁, ← mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h₂₁ h₂₂))
      (Real.rpow_nonneg hr.le _)
  have h₃ : ‖3 * (x i * x j * x k) * r ^ (-5 : ℝ)‖ ≤ 3 * (r ^ 2)⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)),
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    have hc₃ : ‖x i‖ * ‖x j‖ * ‖x k‖ ≤ r ^ 3 := by
      rw [pow_succ, pow_two]
      exact mul_le_mul (mul_le_mul (hc i) (hc j) (norm_nonneg _) hr.le) (hc k) (norm_nonneg _) (by positivity)
    calc
      _ = 3 * (‖x i‖ * ‖x j‖ * ‖x k‖) * r ^ (-5 : ℝ) := by ring
      _ ≤ 3 * r ^ 3 * r ^ (-5 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃ (by norm_num)) (Real.rpow_nonneg hr.le _)
      _ = _ := by rw [mul_assoc, hp₃]
  rw [longitudinalGreenGradient, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 32 * Real.pi)]
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) (by positivity)).trans_eq ?_
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
