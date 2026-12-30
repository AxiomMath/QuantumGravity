import QG.ScalarModel.NullProfiles

/-! Uniform bounds for the positive wave energy weight and the potential jets. -/

noncomputable section

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The energy weight controls the degree and the differentiated principal term.
Away from the axis it is also bounded by the squared degree scale. -/
theorem stationWaveCoefficients {B : ℝ} (hB : 1 ≤ B) :
    ∃ L ≥ (1:ℝ), ∀ (m : ModeIndex) (x k v : ℝ),
      0 < x → x ≤ B → B⁻¹ ≤ k → k ≤ B → |v| ≤ B →
      let a := angular m
      let D := 1+(m.degree:ℝ)
      let W := 1+a*k/x^2
      1 ≤ W ∧ D^2 ≤ L*W ∧ |W - (a*k/x^2+v)| ≤ L ∧
        (B⁻¹ ≤ x → W ≤ L*D^2) ∧
        ∀ u' v' : ℝ, |u'| ≤ B → |v'| ≤ B →
          |a*u'| ≤ L*W ∧ |a*u'+v'| ≤ L*D^2 := by
  let L := 2*B^4
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hB3 : 1 ≤ B^3 := one_le_pow₀ hB
  have hB34 : B^3 ≤ B^4 := pow_le_pow_right₀ hB (by decide)
  have hB4 : B ≤ B^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (show (1:ℕ) ≤ 4 by decide)
  have h4L : B^4 ≤ L := by
    dsimp only [L]
    linarith only [(one_le_pow₀ hB : 1 ≤ B^4)]
  refine ⟨L, (one_le_pow₀ hB : 1 ≤ B^4).trans h4L, ?_⟩
  intro m x k v hx hxB hk hkB hv a D W
  have ha : 0 ≤ a := by
    dsimp only [a,angular]
    positivity
  have hD₁ : 1+a ≤ D^2 := by
    dsimp only [a,D,angular]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m.degree]
  have hD₂ : D^2 ≤ 2*(1+a) := by
    dsimp only [a,D,angular]
    nlinarith only [sq_nonneg (m.degree:ℝ)]
  have hInv (y : ℝ) (hy : B⁻¹ ≤ y) : 1 ≤ B*y := by
    rw [← one_div,div_le_iff₀ hB0] at hy
    simpa only [mul_comm] using hy
  have hk0 : 0 ≤ k := (inv_nonneg.mpr hB0.le).trans hk
  have hx2 : 0 < x^2 := pow_pos hx 2
  have hWone : 1 ≤ W := by
    dsimp only [W]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hk0) hx2.le)
  have hWpos : 0 ≤ W := zero_le_one.trans hWone
  have hA : a ≤ B^3*(a*k/x^2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hx2).mpr
    calc
      a*x^2 ≤ a*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxB 2) ha
      _ ≤ a*B^2*(B*k) := le_mul_of_one_le_right (mul_nonneg ha (sq_nonneg B)) (hInv k hk)
      _ = B^3*(a*k) := by ring
  have hWmass : 1+a ≤ B^3*W := by
    calc
      1+a ≤ B^3+B^3*(a*k/x^2) := add_le_add hB3 hA
      _ = B^3*W := by dsimp only [W]; ring
  refine ⟨hWone, ?_, ?_, ?_, ?_⟩
  · calc
      D^2 ≤ 2*(1+a) := hD₂
      _ ≤ 2*(B^3*W) := mul_le_mul_of_nonneg_left hWmass (by norm_num)
      _ = (2*B^3)*W := by ring
      _ ≤ L*W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB34 (by norm_num)) hWpos
  · rw [show W - (a*k/x^2+v) = 1-v by dsimp only [W]; ring,sub_eq_add_neg]
    calc
      |1 + -v| ≤ |(1:ℝ)| + |-v| := abs_add_le _ _
      _ = 1 + |v| := by rw [abs_one,abs_neg]
      _ ≤ 2*B := by linarith only [hB,hv]
      _ ≤ L := mul_le_mul_of_nonneg_left hB4 (by norm_num)
  · intro hxLower
    have hBx : 1 ≤ B^2*x^2 := by
      rw [← mul_pow]
      exact one_le_pow₀ (hInv x hxLower)
    have hTerm : a*k/x^2 ≤ B^3*a := by
      apply (div_le_iff₀ hx2).mpr
      calc
        a*k ≤ a*B := mul_le_mul_of_nonneg_left hkB ha
        _ ≤ a*B*(B^2*x^2) := le_mul_of_one_le_right (mul_nonneg ha hB0.le) hBx
        _ = B^3*a*x^2 := by ring
    calc
      W ≤ B^3+B^3*a := add_le_add hB3 hTerm
      _ = B^3*(1+a) := by ring
      _ ≤ B^3*D^2 := mul_le_mul_of_nonneg_left hD₁ (pow_nonneg hB0.le 3)
      _ ≤ L*D^2 := mul_le_mul_of_nonneg_right (hB34.trans h4L) (sq_nonneg D)
  · intro u' v' hu' hv'
    have hJet : |a*u'| ≤ B*a := by
      rw [abs_mul,abs_of_nonneg ha,mul_comm B a]
      exact mul_le_mul_of_nonneg_left hu' ha
    constructor
    · calc
        |a*u'| ≤ B*a := hJet
        _ ≤ B*(1+a) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB0.le
        _ ≤ B*(B^3*W) := mul_le_mul_of_nonneg_left hWmass hB0.le
        _ = B^4*W := by ring
        _ ≤ L*W := mul_le_mul_of_nonneg_right h4L hWpos
    · calc
        |a*u'+v'| ≤ |a*u'|+|v'| := abs_add_le _ _
        _ ≤ B*a+B := add_le_add hJet hv'
        _ = B*(1+a) := by ring
        _ ≤ B*D^2 := mul_le_mul_of_nonneg_left hD₁ hB0.le
        _ ≤ L*D^2 := mul_le_mul_of_nonneg_right (hB4.trans h4L) (sq_nonneg D)

end QG.Scalar.Measurements.Stations
