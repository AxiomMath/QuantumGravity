import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared

/-! Annular tests control the incident amplitude on the entire upper energy cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

private theorem flight_cut_weight_indicator (A : Set Space3) (W : Space3 → ℝ) (f : Amp) :
    weightAmp (A.indicator W) f = A.indicator (weightAmp W f) := by
  funext k
  by_cases hk : k ∈ A <;> simp [weightAmp, hk]

theorem flight_incident_cut {c : Constants} {f : Amp} (hf : Amplitude f)
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
    let S := {k : Space3 | c.hbar * ‖k‖ ≤ R}
    (∀ y : Amp, Amplitude y → (∃ a > (0:ℝ), ∀ᵐ k ∂volume,
      y k ≠ 0 → a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R) →
      |(pairAmp (weightAmp W y) f).im| ≤ D * normAmp y) →
    Amplitude (S.indicator (weightAmp W f)) ∧ normAmp (S.indicator (weightAmp W f)) ≤ D := by
  intro W S hTest
  let δ (n : ℕ) : ℝ := R * (1 / (n + 1))
  let A (n : ℕ) : Set Space3 := {k | δ n ≤ ‖k‖ ∧ k ∈ S}
  let v (n : ℕ) : Amp := (A n).indicator (weightAmp W f)
  have hδ (n : ℕ) : 0 < δ n := mul_pos hR (by positivity)
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
  have hEnergy : Measurable (fun k : Space3 => c.hbar * ‖k‖) :=
    measurable_const.mul continuous_norm.measurable
  have hW : Measurable W :=
    measurable_const.add (Real.continuous_sqrt.measurable.comp hEnergy).inv
  have hS : MeasurableSet S := measurableSet_le hEnergy measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter hS
  have hv (n : ℕ) : Amplitude (v n) := by
    let C : ℝ := 1 + (Real.sqrt (c.hbar * δ n))⁻¹
    have hC : 0 < C := by dsimp [C]; positivity
    have hBound : ∀ᵐ k ∂volume, |(A n).indicator W k| ≤ C := by
      refine ae_of_all _ fun k => ?_
      by_cases hk : k ∈ A n
      · rw [indicator_of_mem hk, abs_of_nonneg (by dsimp [W]; positivity)]
        exact add_le_add_right (inv_anti₀ (Real.sqrt_pos.2 (mul_pos c.quantum (hδ n)))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 c.quantum.le))) 1
      · rw [indicator_of_notMem hk, abs_zero]
        exact hC.le
    change Amplitude ((A n).indicator (weightAmp W f))
    rw [← flight_cut_weight_indicator]
    exact (QG.Scalar.Laboratory.faceGreen_bounded_weight (hW.indicator (hA n)) hC.le hBound hf).1
  have hNorm (n : ℕ) : normAmp (v n) ≤ D := by
    have hSupport : ∃ a > (0 : ℝ), ∀ᵐ k ∂volume,
        (Complex.I • v n) k ≠ 0 → a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R := by
      refine ⟨δ n, hδ n, ae_of_all _ fun k hk => ?_⟩
      have hkA : k ∈ A n := by
        by_contra hn
        exact hk (by simp [v, Pi.smul_apply, hn])
      exact hkA
    have hPair : pairAmp (Complex.I • v n) (weightAmp W f) =
        pairAmp (Complex.I • v n) (v n) := by
      apply integral_congr_ae
      refine ae_of_all _ fun k => ?_
      by_cases hk : k ∈ A n
      · simp only [v, indicator_of_mem hk]
      · simp [v, Pi.smul_apply, hk]
    have h := hTest (Complex.I • v n) (amplitude_smul _ (hv n)) hSupport
    rw [QG.Scalar.Laboratory.faceGreen_weight_pair, hPair, pair_smul_left, Complex.conj_I, pair_norm_sq (hv n)] at h
    rw [neg_mul, Complex.neg_im, Complex.I_mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
      abs_neg, abs_of_nonneg (sq_nonneg _)] at h
    have hPhase : normAmp (Complex.I • v n) = normAmp (v n) := by
      rw [← ampLp_norm (amplitude_smul _ (hv n)), ampLp_smul _ (hv n), norm_smul,
        Complex.norm_I, one_mul, ampLp_norm (hv n)]
    rw [hPhase] at h
    by_contra! hTooLarge
    exact (not_lt_of_ge h) (by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right hTooLarge (hD.trans_lt hTooLarge))
  apply QG.Scalar.Laboratory.faceGreen_amplitude_of_ae_limit hv ?_ ?_ ?_ hD tendsto_const_nhds hNorm
  · rw [← flight_cut_weight_indicator]
    change AEStronglyMeasurable (fun k => ((S.indicator W k : ℝ) : ℂ) • packFrame f k) volume
    exact (Complex.continuous_ofReal.measurable.comp (hW.indicator hS)).aestronglyMeasurable.smul
      (packFrame_memLp f hf).aestronglyMeasurable
  · rw [← flight_cut_weight_indicator]
    exact hf.2.mono fun k hk => screen_smul ((S.indicator W k : ℝ) : ℂ) hk
  · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    apply tendsto_const_nhds.congr'
    filter_upwards [hd.eventually (eventually_lt_nhds (norm_pos_iff.mpr hk))] with n hn
    have hMem : k ∈ A n ↔ k ∈ S := and_iff_right hn.le
    change packFrame (S.indicator (weightAmp W f)) k =
      packFrame ((A n).indicator (weightAmp W f)) k
    by_cases hkS : k ∈ S
    · simp only [packFrame, indicator_of_mem hkS, indicator_of_mem (hMem.mpr hkS)]
    · simp only [packFrame, indicator_of_notMem hkS, indicator_of_notMem (mt hMem.mp hkS)]

end QG.Scalar.Fields
