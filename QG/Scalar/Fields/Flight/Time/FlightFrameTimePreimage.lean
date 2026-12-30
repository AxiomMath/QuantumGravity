import QG.Scalar.Fields.Flight.Time.FlightFrameTimeNegative
import QG.Scalar.Geometry.Flow.TangentLaws

/-! A bounded infrared truncation of the inverse radial vector field. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_frame_time_preimage (c : Constants) :
    ∃ C ≥ (1:ℝ), ∀ {v : Amp}, AmpCore c v → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
    ∃ w : Amp, SmoothEnergy w ∧
      (∀ k, 1 ≤ ‖k‖ → vectorField w k = v k) ∧
      xNorm 2 (v-vectorField w) ≤ C * t * normAmp (toAmp c v) ∧
      xNorm 2 (vectorField w) ≤ xNorm 2 v ∧
      xNorm 3 w ≤ C * (t⁻¹)^2 * xNorm 2 v := by
  let C : ℝ := max 2 (2 * Real.sqrt c.hbar)
  have hC₂ : 2 ≤ C := le_max_left _ _
  have hCq : 2 * Real.sqrt c.hbar ≤ C := le_max_right _ _
  refine ⟨C, (by norm_num : (1 : ℝ) ≤ 2).trans hC₂, ?_⟩
  intro v hv t ht ht₁
  let high : Set Space3 := {k | t^2 ≤ ‖k‖}
  let low : Set Space3 := {k | ‖k‖ < t^2}
  let χ : Space3 → ℝ := high.indicator (fun _ => 1)
  let s : Space3 → ℝ := high.indicator (fun k => ‖k‖⁻¹)
  let w : Amp := Complex.I • weightedAmp v s
  let R := (t⁻¹)^2
  have hr : 0 < t^2 := pow_pos ht _
  have hr₁ : t^2 ≤ 1 := pow_le_one₀ ht.le ht₁
  have hRinv : R = (t^2)⁻¹ := inv_pow t 2
  have hR₀ : 0 ≤ R := sq_nonneg _
  have hR₁ : 1 ≤ R := by rw [hRinv, one_le_inv₀ hr]; exact hr₁
  have hHigh : MeasurableSet high := measurableSet_le measurable_const measurable_norm
  have hLow : MeasurableSet low := measurableSet_lt measurable_norm measurable_const
  have hχ : Measurable χ := measurable_const.indicator hHigh
  have hs : Measurable s := measurable_norm.inv.indicator hHigh
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    by_cases hk : k ∈ high <;> simp [χ, hk]
  have hInvBound (k : Space3) (hk : k ∈ high) : ‖k‖⁻¹ ≤ R := by
    rw [hRinv]
    exact (inv_le_inv₀ (hr.trans_le hk) hr).2 hk
  have hsBound (k : Space3) : |s k| ≤ R := by
    by_cases hk : k ∈ high
    · dsimp only [s]
      rw [indicator_of_mem hk, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
      exact hInvBound k hk
    · dsimp only [s]
      rw [indicator_of_notMem hk, abs_zero]
      exact hR₀
  have hWeight (m : ℕ) (u : Amp) (a : Space3 → ℝ) :
      xWeight m (weightedAmp u a) = weightedAmp (xWeight m u) a := by
    funext k
    simp only [xWeight, weightedAmp, smul_comm (bracket k ^ m) (a k)]
  have hXw (m : ℕ) : xWeight m w = Complex.I • weightedAmp (xWeight m v) s := by
    rw [show w = Complex.I • weightedAmp v s from rfl, ← hWeight]
    funext k
    simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (bracket k ^ m) Complex.I]
  have hw : SmoothEnergy w := by
    intro m
    rw [X, hXw]
    exact amplitude_smul _ (weighted_amp_of_bound (hv.1 m) hs hR₀ hsBound)
  have hVector : vectorField w = weightedAmp v χ := by
    funext k a
    by_cases hk : k ∈ high
    · have hk₀ : (‖k‖ : ℂ) ≠ 0 := by exact_mod_cast (hr.trans_le hk).ne'
      simp only [w, s, χ, indicator_of_mem hk, vectorField, weightedAmp, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_one, one_mul]
      calc
        _ = (-Complex.I * Complex.I) * ((‖k‖ : ℂ) * (‖k‖ : ℂ)⁻¹) * v k a := by ring
        _ = _ := by rw [neg_mul, Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hk₀, mul_one, one_mul]
    · simp [w, s, χ, indicator_of_notMem hk, vectorField, weightedAmp]
  have hAgree (k : Space3) (hk : 1 ≤ ‖k‖) : vectorField w k = v k := by
    have hk' : k ∈ high := hr₁.trans hk
    simp only [hVector, weightedAmp, χ, indicator_of_mem hk', one_smul]
  have hVectorNorm : xNorm 2 (vectorField w) ≤ xNorm 2 v := by
    rw [xNorm, hVector, hWeight]
    simpa only [one_mul, xNorm] using normAmp_weighted_le (hv.1 2) hχ zero_le_one hχBound
  have hBracket : Continuous bracket := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hBracketBound (k : Space3) : bracket k ≤ 1 + ‖k‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [norm_nonneg k]⟩
  let b (k : Space3) := bracket k * s k
  have hb : Measurable b := hBracket.measurable.mul hs
  have hbBound (k : Space3) : |b k| ≤ 2 * R := by
    by_cases hk : k ∈ high
    · have hk₀ : 0 < ‖k‖ := hr.trans_le hk
      dsimp only [b, s]
      have hBr : 0 ≤ bracket k := Real.sqrt_nonneg _
      rw [indicator_of_mem hk, abs_of_nonneg (mul_nonneg hBr (inv_nonneg.mpr hk₀.le))]
      calc
        _ ≤ (1 + ‖k‖) * ‖k‖⁻¹ :=
          mul_le_mul_of_nonneg_right (hBracketBound k) (inv_nonneg.mpr hk₀.le)
        _ = ‖k‖⁻¹ + 1 := by rw [add_mul, one_mul, mul_inv_cancel₀ hk₀.ne']
        _ ≤ R + R := add_le_add (hInvBound k hk) hR₁
        _ = 2 * R := (two_mul _).symm
    · simp only [b, s, indicator_of_notMem hk, mul_zero, abs_zero]
      exact mul_nonneg (by norm_num) hR₀
  have hw₃ : xWeight 3 w = Complex.I • weightedAmp (xWeight 2 v) b := by
    rw [hXw]
    congr 1
    funext k
    simp only [weightedAmp, xWeight, b, smul_smul]
    congr 1
    ring
  have hINorm {u : Amp} (hu : Amplitude u) : normAmp (Complex.I • u) = normAmp u := by
    rw [← ampLp_norm (amplitude_smul _ hu), ampLp_smul _ hu, norm_smul, Complex.norm_I,
      one_mul, ampLp_norm hu]
  have hCost : xNorm 3 w ≤ C * R * xNorm 2 v := by
    have hAmp := weighted_amp_of_bound (hv.1 2) hb (mul_nonneg (by norm_num) hR₀) hbBound
    rw [xNorm, hw₃, hINorm hAmp]
    exact (normAmp_weighted_le (hv.1 2) hb (mul_nonneg (by norm_num) hR₀) hbBound).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hR₀) (Real.sqrt_nonneg _))
  let e : Space3 → ℝ := low.indicator (fun k => bracket k ^ 2 * Real.sqrt (c.hbar * ‖k‖))
  have he : Measurable e :=
    ((hBracket.measurable.pow_const 2).mul ((measurable_const.mul measurable_norm).sqrt)).indicator hLow
  have heBound (k : Space3) : |e k| ≤ C * t := by
    by_cases hk : k ∈ low
    · have hk₁ : ‖k‖ ≤ 1 := (le_of_lt hk).trans hr₁
      have hSq : bracket k ^ 2 ≤ 2 := by
        rw [bracket, Real.sq_sqrt (by positivity)]
        nlinarith only [pow_le_one₀ (norm_nonneg k) hk₁ (n := 2)]
      have hRoot : Real.sqrt ‖k‖ ≤ t := Real.sqrt_le_iff.mpr ⟨ht.le, le_of_lt hk⟩
      dsimp only [e]
      rw [indicator_of_mem hk, abs_of_nonneg (by positivity), Real.sqrt_mul c.quantum.le]
      calc
        _ ≤ 2 * (Real.sqrt c.hbar * t) :=
          mul_le_mul hSq (mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _))
            (by positivity) (by norm_num)
        _ = (2 * Real.sqrt c.hbar) * t := (mul_assoc _ _ _).symm
        _ ≤ C * t := mul_le_mul_of_nonneg_right hCq ht.le
    · simp only [e, indicator_of_notMem hk, abs_zero]
      exact mul_nonneg (zero_le_two.trans hC₂) ht.le
  have hDiff : xWeight 2 (v - vectorField w) =ᵐ[volume] weightedAmp (toAmp c v) e := by
    rw [hVector]
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk₀
    by_cases hk : k ∈ low
    · have hk' : k ∉ high := by
        change ¬ t^2 ≤ ‖k‖
        exact not_le.mpr (show ‖k‖ < t^2 from hk)
      have hRoot : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk₀))).ne'
      simp only [xWeight, weightedAmp, toAmp, Pi.sub_apply, χ, indicator_of_notMem hk', e,
        indicator_of_mem hk, zero_smul, sub_zero, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hRoot, mul_one]
    · have hk' : k ∈ high := by
        change t^2 ≤ ‖k‖
        exact le_of_not_gt (show ¬ ‖k‖ < t^2 from hk)
      simp only [xWeight, weightedAmp, toAmp, Pi.sub_apply, χ, indicator_of_mem hk', e,
        indicator_of_notMem hk, one_smul, sub_self, smul_zero, zero_smul]
  have hNormDiff : xNorm 2 (v - vectorField w) = normAmp (weightedAmp (toAmp c v) e) := by
    unfold xNorm normAmp
    rw [realFrame_pair_congr hDiff hDiff]
  have hResidual : xNorm 2 (v - vectorField w) ≤ C * t * normAmp (toAmp c v) :=
    hNormDiff.trans_le
      (normAmp_weighted_le hv.2 he (mul_nonneg (zero_le_two.trans hC₂) ht.le) heBound)
  exact ⟨w, hw, hAgree, hResidual, hVectorNorm, hCost⟩

end QG.Scalar.Fields
