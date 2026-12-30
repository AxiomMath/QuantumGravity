import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Laboratory.Communication.Controllers.JointRatio

/-! Polynomial moments of the dilated ordinary centre. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (weighted_amplitude_of_X)
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)

set_option autoImplicit false

/-- The plain amplitude pays for the joint label weight at low momentum,
and the corresponding energy norm pays at high momentum. -/
theorem centre_moment (c : Constants) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {y : Amp}, X m y → Amplitude (toAmp c y) →
      ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ L →
        let f := t • dilate L (toAmp c y)
        Amplitude (weightAmp (jointLabelWeight m) f) ∧
          normAmp (weightAmp (jointLabelWeight m) f) ≤ C * L * (normAmp (toAmp c y) + xNorm m y) := by
  let A : ℝ := 2 ^ m
  let B := (Real.sqrt c.hbar)⁻¹
  let C := A * (1 + B)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hC : 0 < C := mul_pos hA (add_pos_of_pos_of_nonneg zero_lt_one hB)
  have hAC : A ≤ C := le_mul_of_one_le_right hA.le (le_add_of_nonneg_right hB)
  have hBC : A * B ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hA.le
  refine ⟨C, hC, ?_⟩
  intro y hy ha L t hL ht f
  have hLp := zero_lt_one.trans_le hL
  let w (k : Space3) := jointLabelWeight m (L⁻¹ • k)
  let lo (k : Space3) := if ‖k‖ ≤ 1 then w k else 0
  let hi (k : Space3) := if ‖k‖ ≤ 1 then 0 else w k * (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hSet : MeasurableSet {k : Space3 | ‖k‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
  have hw : Measurable w := by unfold w jointLabelWeight; fun_prop
  have hlo : Measurable lo := Measurable.ite hSet hw measurable_const
  have hhi : Measurable hi := Measurable.ite hSet measurable_const (hw.mul (by fun_prop))
  have hw₀ (k : Space3) : 0 ≤ w k := by dsimp [w, jointLabelWeight]; positivity
  have hwBound (k : Space3) : w k ≤ (1 + ‖k‖) ^ m := by
    have hRadius : ‖L⁻¹ • k‖ ≤ ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLp.le)]
      exact mul_le_of_le_one_left (norm_nonneg k) (inv_le_one_of_one_le₀ hL)
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hRadius) m
  have hLoBound (k : Space3) : |lo k| ≤ C := by
    by_cases hk : ‖k‖ ≤ 1
    · rw [show lo k = w k by simp [lo, hk], abs_of_nonneg (hw₀ k)]
      exact (hwBound k).trans ((pow_le_pow_left₀ (by positivity) (by linarith) m :
        (1 + ‖k‖) ^ m ≤ 2 ^ m).trans hAC)
    · simpa only [lo, ite_eq_right hk, abs_zero] using hC.le
  have hHiBound (k : Space3) : |hi k| ≤ C * bracket k ^ m := by
    by_cases hk : ‖k‖ ≤ 1
    · simp only [hi, ite_eq_left hk, abs_zero]
      exact mul_nonneg hC.le (pow_nonneg (Real.sqrt_nonneg _) _)
    · have hS : Real.sqrt c.hbar ≤ Real.sqrt (c.hbar * ‖k‖) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le (le_of_lt (lt_of_not_ge hk)))
      have hInv : (Real.sqrt (c.hbar * ‖k‖))⁻¹ ≤ B := inv_anti₀ (Real.sqrt_pos.2 c.quantum) hS
      have hbr₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      have hbr₂ : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      rw [show hi k = w k * (Real.sqrt (c.hbar * ‖k‖))⁻¹ by simp [hi, hk],
        abs_of_nonneg (mul_nonneg (hw₀ k) (by positivity))]
      calc
        _ ≤ (2 * bracket k) ^ m * B := mul_le_mul
          ((hwBound k).trans (pow_le_pow_left₀ (by positivity) (by linarith) m)) hInv
          (by positivity) (by positivity)
        _ = (A * B) * bracket k ^ m := by dsimp [A]; rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by positivity)
  have hWeightZero : xWeight 0 (toAmp c y) = toAmp c y := by
    funext k
    simp only [xWeight, weightedAmp, pow_zero, one_smul]
  have hZero : X 0 (toAmp c y) := by simpa only [X, hWeightZero] using ha
  obtain ⟨hLow, hLowN⟩ := weighted_amplitude_of_X hZero hlo (B := C) (fun k => by
    simpa only [pow_zero, mul_one] using hLoBound k)
  obtain ⟨hHigh, hHighN⟩ := weighted_amplitude_of_X hy hhi hHiBound
  have hSplit : weightAmp w (toAmp c y) = weightedAmp (toAmp c y) lo + weightedAmp y hi := by
    funext k
    by_cases hk : ‖k‖ ≤ 1
    · simp only [lo, hi, ite_eq_left hk, weightAmp, weightedAmp, Pi.add_apply,
        zero_smul, add_zero, Complex.coe_smul]
    · simp only [lo, hi, ite_eq_right hk, weightAmp, toAmp, weightedAmp, Pi.add_apply,
        zero_smul, zero_add, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
  have hWeighted : Amplitude (weightAmp w (toAmp c y)) := hSplit.symm ▸ amplitude_add hLow hHigh
  have hWeightedN : normAmp (weightAmp w (toAmp c y)) ≤ C * (normAmp (toAmp c y) + xNorm m y) := by
    rw [hSplit, ← ampLp_norm (amplitude_add hLow hHigh), ampLp_add hLow hHigh, mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa only [ampLp_norm hLow, xNorm, hWeightZero] using hLowN)
      (by simpa only [ampLp_norm hHigh, xNorm] using hHighN))
  let d := dilate L (weightAmp w (toAmp c y))
  have hd : Amplitude d := dilate_valid hLp hWeighted
  have hdN : normAmp d = normAmp (weightAmp w (toAmp c y)) := by
    simp only [d, normAmp, dilate_pair hLp]
  have hDilation : weightAmp (jointLabelWeight m) (dilate L (toAmp c y)) = d := by
    funext k i
    have hwk : w (L • k) = jointLabelWeight m k := by
      dsimp only [w]
      rw [smul_smul, inv_mul_cancel₀ hLp.ne', one_smul]
    simp only [d, weightAmp, dilate, Pi.smul_apply, smul_eq_mul, hwk]
    ring
  have hScale : weightAmp (jointLabelWeight m) f = t • d := by
    rw [← hDilation]
    funext k i
    simp only [f, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [hScale]
  have htValid : Amplitude (t • d) := amplitude_smul (t : ℂ) hd
  refine ⟨htValid, ?_⟩
  rw [← ampLp_norm htValid, show t • d = (t : ℂ) • d from rfl,
    ampLp_smul _ hd, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hd, hdN]
  calc
    _ ≤ L * (C * (normAmp (toAmp c y) + xNorm m y)) :=
      mul_le_mul ht hWeightedN (Real.sqrt_nonneg _) hLp.le
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
