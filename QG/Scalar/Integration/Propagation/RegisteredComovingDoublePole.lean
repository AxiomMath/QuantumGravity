import QG.Scalar.Integration.Propagation.RegisteredComovingPole

/-! The two free label weights pay the least-radius singularity on the whole momentum plane. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Fields
open QG.Scalar.Geometry (whiteLegMajorant whiteLegMajorant_nonneg)
open private labelWeight_nonneg from QG.Boson.LabelBounds.Schwartz

set_option autoImplicit false

private theorem inverse_sqrt_le_radial (r s : ℝ) (hr : 0 ≤ r) (hs : s ≤ -1 / 2) :
    (Real.sqrt r)⁻¹ ≤ 1 + r ^ s := by
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr, Real.sqrt_zero, inv_zero]
    positivity
  · by_cases h : r ≤ 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
      exact (Real.rpow_le_rpow_of_exponent_ge hr h (by linarith : s ≤ -(1 / 2 : ℝ))).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hSqrt : 1 ≤ Real.sqrt r := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_of_not_ge h)
      exact (inv_le_one_of_one_le₀ hSqrt).trans (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))

private theorem inverse_min_le_weights (k : Shell 3) :
    (Real.sqrt (responseMinRadius k))⁻¹ ≤
      labelWeight 0 (k 0) * labelWeight 0 (k 2) * (1 + whiteLegMajorant 0 (k 1)) := by
  have hLabel (i : Fin 3) : (Real.sqrt ‖k i‖)⁻¹ ≤ labelWeight 0 (k i) := by
    simpa only [labelWeight, pow_zero, one_mul] using
      inverse_sqrt_le_radial ‖k i‖ (-3 / 4) (norm_nonneg _) (by norm_num)
  have hWhite : (Real.sqrt ‖k 1‖)⁻¹ ≤ 1 + whiteLegMajorant 0 (k 1) := by
    unfold whiteLegMajorant
    split_ifs with h
    · exact inverse_sqrt_le_radial ‖k 1‖ (-(11 / 16)) (norm_nonneg _) (by norm_num)
    · have hRadius : 1 ≤ ‖k 1‖ := by
        simp only [pow_zero, div_one] at h
        exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_of_not_ge h)
      have hSqrt : 1 ≤ Real.sqrt ‖k 1‖ := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hRadius
      simpa only [add_zero] using inv_le_one_of_one_le₀ hSqrt
  have hWeight (i : Fin 3) : 1 ≤ labelWeight 0 (k i) := by
    rw [labelWeight, pow_zero, one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have h₀ := hWeight 0
  have h₂ := hWeight 2
  have h₁ : 1 ≤ 1 + whiteLegMajorant 0 (k 1) :=
    le_add_of_nonneg_right (whiteLegMajorant_nonneg _ _)
  rw [responseMinRadius]
  by_cases h : ‖k 0‖ ≤ min ‖k 1‖ ‖k 2‖
  · rw [min_eq_left h, mul_assoc]
    exact (hLabel 0).trans (le_mul_of_one_le_right (zero_le_one.trans h₀)
      (one_le_mul_of_one_le_of_one_le h₂ h₁))
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : ‖k 1‖ ≤ ‖k 2‖
    · rw [min_eq_left h']
      exact hWhite.trans (le_mul_of_one_le_left (zero_le_one.trans h₁)
        (one_le_mul_of_one_le_of_one_le h₀ h₂))
    · rw [min_eq_right (le_of_not_ge h'), mul_right_comm]
      exact (hLabel 2).trans (le_mul_of_one_le_left (zero_le_one.trans h₂)
        (one_le_mul_of_one_le_of_one_le h₀ h₁))

private theorem white_label_le_pole (p : Space3) :
    (1 + whiteLegMajorant 0 p) * labelWeight 0 p ≤ 2 * (1 + ‖p‖) ^ 2 * pole p := by
  have hPolynomial : 1 ≤ (1 + ‖p‖) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hProduct : 0 ≤ labelWeight 0 p * whiteLegMajorant 0 p :=
    mul_nonneg (labelWeight_nonneg _ _) (whiteLegMajorant_nonneg _ _)
  have hScaled := le_mul_of_one_le_left hProduct hPolynomial
  have hPole : (1 + ‖p‖) ^ 2 * pole p =
      (1 + ‖p‖) ^ 2 * (labelWeight 0 p * whiteLegMajorant 0 p) + 1 := by
    rw [pole, mul_add, mul_inv_cancel₀ (by positivity)]
  rw [mul_assoc, hPole, add_mul, one_mul, mul_comm (whiteLegMajorant 0 p)]
  by_cases h : 0 < ‖p‖ ∧ ‖p‖ ≤ 1
  · have hWhite : 1 ≤ whiteLegMajorant 0 p := by
      rw [whiteLegMajorant, pow_zero, div_one, ite_eq_left (h.2.trans (by norm_num))]
      calc
        1 = ‖p‖ ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h.1 h.2 (by norm_num)
    have hLabel := le_mul_of_one_le_right (labelWeight_nonneg 0 p) hWhite
    linarith only [hScaled, hLabel]
  · have hLabel : labelWeight 0 p ≤ 2 := by
      rw [labelWeight, pow_zero, one_mul]
      by_cases hZero : ‖p‖ = 0
      · rw [hZero, Real.zero_rpow (by norm_num : (-3 / 4 : ℝ) ≠ 0)]
        norm_num
      · have hPos := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hZero)
        have hOne : 1 ≤ ‖p‖ := le_of_not_ge (fun hLe => h ⟨hPos, hLe⟩)
        have hPower := Real.rpow_le_one_of_one_le_of_nonpos hOne (by norm_num : (-3 / 4 : ℝ) ≤ 0)
        linarith only [hPower]
    linarith only [hScaled, hLabel, hProduct]

/-- A uniform bound on the original zero-sum triple with the order-`m+2`
weight on each free leg and the integrable pole on the contracted leg. -/
theorem double_pole (m : ℕ) (k : Shell 3) (hk : ∑ i, k i = 0) :
    (Real.sqrt (responseMinRadius k))⁻¹ * labelWeight m (k 1) ≤
      2 * pole (k 1) * (labelWeight (m+2) (k 0) * labelWeight (m+2) (k 2)) := by
  have hTriangle : ‖k 1‖ ≤ ‖k 0‖ + ‖k 2‖ := by
    have he : k 1 = -(k 0 + k 2) := eq_neg_iff_add_eq_zero.mpr (by
      simpa [Fin.sum_univ_three, add_assoc, add_left_comm, add_comm] using hk)
    rw [he, norm_neg]
    exact norm_add_le _ _
  have hTransfer : 1 + ‖k 1‖ ≤ (1 + ‖k 0‖) * (1 + ‖k 2‖) := by
    nlinarith only [hTriangle, mul_nonneg (norm_nonneg (k 0)) (norm_nonneg (k 2))]
  let W := labelWeight 0 (k 0) * labelWeight 0 (k 2)
  have hW : 0 ≤ W := mul_nonneg (labelWeight_nonneg _ _) (labelWeight_nonneg _ _)
  calc
    _ ≤ W * (1 + whiteLegMajorant 0 (k 1)) * labelWeight m (k 1) :=
      mul_le_mul_of_nonneg_right (inverse_min_le_weights k) (labelWeight_nonneg _ _)
    _ = (W * (1 + ‖k 1‖) ^ m) * ((1 + whiteLegMajorant 0 (k 1)) * labelWeight 0 (k 1)) := by
      simp only [labelWeight, pow_zero, one_mul]
      ring
    _ ≤ (W * (1 + ‖k 1‖) ^ m) * (2 * (1 + ‖k 1‖) ^ 2 * pole (k 1)) :=
      mul_le_mul_of_nonneg_left (white_label_le_pole _) (by positivity)
    _ = 2 * pole (k 1) * (W * (1 + ‖k 1‖) ^ (m + 2)) := by
      rw [pow_add]
      ring
    _ ≤ 2 * pole (k 1) * (W * ((1 + ‖k 0‖) * (1 + ‖k 2‖)) ^ (m + 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTransfer _) hW)
        (mul_nonneg (by norm_num) (pole_nonneg _))
    _ = _ := by
      simp only [W, labelWeight, pow_zero, one_mul, mul_pow]
      ring

end QG.Scalar.Integration.RegisteredQuiet
