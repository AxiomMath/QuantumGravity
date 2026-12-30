import QG.Boson.LabelBounds
import QG.Scalar.Fields.Operators.Infrared

/-! The inverse-frequency norm of the energy prepared from label data. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private pointMul_bound from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false

/-- Inverse of the radial Fourier frequency. Its value at the origin is zero. -/
def newtonInverseFrequency (k : Space3) : ℝ := ‖k‖⁻¹

private theorem inv_sqrt_le_labelWeight (k : Space3) :
    (Real.sqrt ‖k‖)⁻¹ ≤ labelWeight 0 k := by
  by_cases hk : k = 0
  · subst k
    simp only [norm_zero, Real.sqrt_zero, inv_zero]
    unfold labelWeight
    positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg k), labelWeight, pow_zero, one_mul]
  by_cases hlow : ‖k‖ ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hk) hlow
      (show (-3 / 4 : ℝ) ≤ -(1 / 2) by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hlow)
      (show -(1 / 2 : ℝ) ≤ 0 by norm_num)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))

/-- The zeroth label weight controls the inverse-frequency energy at entry. -/
theorem newton_inverse_frequency (c : Constants) {x : Amp} (hx : Amplitude x)
    (hw : Amplitude (weightAmp (labelWeight 0) x)) :
    Amplitude (weightAmp newtonInverseFrequency (toEnergy c x)) ∧
      normAmp (weightAmp newtonInverseFrequency (toEnergy c x)) ≤
        Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 0) x) := by
  let w (k : Space3) := Real.sqrt c.hbar * (Real.sqrt ‖k‖)⁻¹
  have hm : Measurable w := measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_norm).inv
  have hbound (k : Space3) : ‖(w k : ℂ)‖ ≤ Real.sqrt c.hbar * ‖(labelWeight 0 k : ℂ)‖ := by
    have hw₀ : 0 ≤ w k := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hlabel : 0 ≤ labelWeight 0 k := by unfold labelWeight; positivity
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw₀, Real.norm_of_nonneg hlabel]
    exact mul_le_mul_of_nonneg_left (inv_sqrt_le_labelWeight k) (Real.sqrt_nonneg _)
  have hsymbol (k : Space3) : newtonInverseFrequency k * Real.sqrt (c.hbar * ‖k‖) = w k := by
    have hcancel : ‖k‖⁻¹ * Real.sqrt ‖k‖ = (Real.sqrt ‖k‖)⁻¹ := by
      by_cases hk : Real.sqrt ‖k‖ = 0
      · simp [hk]
      calc
        _ = (Real.sqrt ‖k‖ * Real.sqrt ‖k‖)⁻¹ * Real.sqrt ‖k‖ := by
          rw [Real.mul_self_sqrt (norm_nonneg k)]
        _ = _ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    unfold w newtonInverseFrequency
    rw [Real.sqrt_mul c.quantum.le, mul_left_comm, hcancel]
  have heq : weightAmp newtonInverseFrequency (toEnergy c x) = weightAmp w x := by
    funext k i
    simp only [weightAmp, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_mul, hsymbol]
  rw [heq]
  exact pointMul_bound (w := fun k => (w k : ℂ)) (v := fun k => (labelWeight 0 k : ℂ))
    hx (Complex.continuous_ofReal.measurable.comp hm) hw hbound

end QG.Scalar.Laboratory
