import QG.ScalarModel.Amplitudes
import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Boson.LegActions
import QG.Boson.AmpSpace

/-! Frequency-weighted bounds for the scaled energy amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson

private theorem bracket_pos (k : Space3) : 0 < bracket k := by
  unfold bracket
  positivity

private theorem sqrt_norm_le_bracket_pow (k : Space3) : Real.sqrt ‖k‖ ≤ bracket k ^ 6 := by
  have h₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖k‖])
  calc
    Real.sqrt ‖k‖ ≤ bracket k := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨(bracket_pos k).le, ?_⟩
      rw [bracket, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖k‖ - 1 / 2)]
    _ ≤ bracket k ^ 6 := le_self_pow₀ h₁ (by decide)

private theorem frequency_toAmp_weight (c : Constants) (k : Space3) :
    ScalarModel.BH.frequency c k * (Real.sqrt (c.hbar * ‖k‖))⁻¹ =
      (c.length / Real.sqrt c.hbar) * Real.sqrt ‖k‖ := by
  by_cases hk : k = 0
  · simp [hk, ScalarModel.BH.frequency]
  have h := (Real.sqrt_pos.2 (norm_pos_iff.mpr hk)).ne'
  rw [ScalarModel.BH.frequency, Real.sqrt_mul c.quantum.le]
  calc
    _ = (c.length / Real.sqrt c.hbar) *
        ((Real.sqrt ‖k‖ * Real.sqrt ‖k‖) * (Real.sqrt ‖k‖)⁻¹) := by
      rw [Real.mul_self_sqrt (norm_nonneg k), mul_inv_rev]
      ring
    _ = _ := by rw [mul_assoc (Real.sqrt ‖k‖), mul_inv_cancel₀ h, mul_one]

private theorem normAmp_le_of_component_le {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ k i, ‖f k i‖ ≤ ‖g k i‖) : normAmp f ≤ normAmp g := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (amplitude_integrable hf hf), ← integral_re (amplitude_integrable hg hg)]
  apply Real.sqrt_le_sqrt
  apply integral_mono (amplitude_integrable hf hf).re (amplitude_integrable hg hg).re
  intro k
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (h k i) 2

/-- The physical frequency removes the low-momentum singular weight in `toAmp`. -/
theorem undilated_frequency (c : Constants) {y : Amp} (hy : X 6 y) :
    Amplitude (weightedAmp (toAmp c y) (ScalarModel.BH.frequency c)) ∧
      normAmp (weightedAmp (toAmp c y) (ScalarModel.BH.frequency c)) ≤
        c.length / Real.sqrt c.hbar * xNorm 6 y := by
  let B := c.length / Real.sqrt c.hbar
  let w (k : Space3) := B * Real.sqrt ‖k‖ / bracket k ^ 6
  let f := weightedAmp (xWeight 6 y) w
  have hB : 0 ≤ B := by unfold B Constants.length; positivity
  have hw_nonneg (k : Space3) : 0 ≤ w k := by unfold w; positivity
  have hw_le (k : Space3) : w k ≤ B :=
    (div_le_iff₀ (pow_pos (bracket_pos k) 6)).mpr
      (mul_le_mul_of_nonneg_left (sqrt_norm_le_bracket_pow k) hB)
  have he : weightedAmp (toAmp c y) (ScalarModel.BH.frequency c) = f := by
    funext k
    change ScalarModel.BH.frequency c k • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • y k) =
      w k • ((bracket k ^ (6 : ℕ)) • y k)
    rw [smul_smul, smul_smul, frequency_toAmp_weight]
    congr 1
    exact (div_mul_cancel₀ _ (pow_ne_zero 6 (bracket_pos k).ne')).symm
  have hb : Amplitude ((B : ℂ) • xWeight 6 y) := amplitude_smul _ hy
  have hnorm (k : Space3) (i : Component) :
      ‖f k i‖ ≤ ‖(((B : ℂ) • xWeight 6 y) : Amp) k i‖ := by
    change ‖w k • xWeight 6 y k i‖ ≤ ‖(B : ℂ) • xWeight 6 y k i‖
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg k),
      Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hw_le k) (norm_nonneg _)
  have hf : Amplitude f := by
    have hw : Continuous w :=
      (continuous_const.mul continuous_norm.sqrt).div
        ((continuous_const.add (continuous_norm.pow 2)).sqrt.pow 6)
        (fun k => pow_ne_zero 6 (bracket_pos k).ne')
    refine ⟨fun i => (hb.1 i).mono ?_ (Eventually.of_forall fun k => hnorm k i), ?_⟩
    · exact hw.measurable.aestronglyMeasurable.smul (hy.1 i).aestronglyMeasurable
    · filter_upwards [hy.2] with k hk using screen_smul (w k : ℂ) hk
  rw [he]
  refine ⟨hf, (normAmp_le_of_component_le hf hb hnorm).trans_eq ?_⟩
  rw [← ampLp_norm hb, ampLp_smul _ hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB,
    ampLp_norm hy]
  rfl

private theorem scaled_frequency_eq (c : Constants) (f : Amp) {L : ℝ} (hL : 0 < L) :
    weightedAmp (L • dilate L f) (ScalarModel.BH.frequency c) =
      dilate L (weightedAmp f (ScalarModel.BH.frequency c)) := by
  funext k i
  change (ScalarModel.BH.frequency c k : ℂ) * ((L : ℂ) * dilate L f k i) =
    ((L ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((ScalarModel.BH.frequency c (L • k) : ℂ) * f (L • k) i)
  simp only [ScalarModel.BH.frequency, norm_smul, Real.norm_of_nonneg hL.le, dilate, Complex.ofReal_mul]
  ring

/-- Multiplying the dilated amplitude by `L` exactly cancels the frequency rescaling. -/
theorem scaled_frequency (c : Constants) {y : Amp} (hy : X 6 y) {L : ℝ} (hL : 0 < L) :
    let u := L • dilate L (toAmp c y)
    Amplitude (weightedAmp u (ScalarModel.BH.frequency c)) ∧
      normAmp (weightedAmp u (ScalarModel.BH.frequency c)) ≤
        c.length / Real.sqrt c.hbar * xNorm 6 y := by
  dsimp only
  rw [scaled_frequency_eq c _ hL]
  obtain ⟨ha, hn⟩ := undilated_frequency c hy
  exact ⟨dilate_valid hL ha, by simpa only [normAmp, dilate_pair hL] using hn⟩

end QG.Scalar.Fields
