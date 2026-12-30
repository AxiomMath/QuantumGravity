import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth annular Green probes suffice for the original low-energy norm.
The transition regions shrink to the endpoints of the low-energy band. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private def faceGreenTransition (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - δ - t) / δ)

private theorem faceGreenTransition_nonneg (δ t : ℝ) :
    0 ≤ faceGreenTransition δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem faceGreenTransition_le (δ t : ℝ) : faceGreenTransition δ t ≤ 1 := by
  unfold faceGreenTransition
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem faceGreenTransition_zero_lower {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    faceGreenTransition δ t = 0 := by
  rw [faceGreenTransition, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) hδ.le), zero_mul]

private theorem faceGreenTransition_zero_upper {δ t : ℝ} (hδ : 0 < δ) (ht : 1 - δ ≤ t) :
    faceGreenTransition δ t = 0 := by
  rw [faceGreenTransition, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) hδ.le), mul_zero]

private def faceGreenSmoothWeight (hbar δ : ℝ) (k : Space3) : ℝ :=
  faceGreenTransition δ (hbar * ‖k‖) * (Real.sqrt (hbar * ‖k‖))⁻¹

private theorem faceGreenSmoothWeight_nonneg (hbar δ : ℝ) (k : Space3) :
    0 ≤ faceGreenSmoothWeight hbar δ k := mul_nonneg (faceGreenTransition_nonneg _ _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem faceGreenSmoothWeight_bound {hbar δ : ℝ} (hδ : 0 < δ) (k : Space3) :
    |faceGreenSmoothWeight hbar δ k| ≤ (Real.sqrt δ)⁻¹ := by
  rw [abs_of_nonneg (faceGreenSmoothWeight_nonneg _ _ _), faceGreenSmoothWeight]
  by_cases hk : hbar * ‖k‖ ≤ δ
  · rw [faceGreenTransition_zero_lower hδ hk, zero_mul]
    positivity
  · exact (mul_le_of_le_one_left (by positivity) (faceGreenTransition_le _ _)).trans
      (inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt (le_of_not_ge hk)))

private theorem faceGreenSmoothWeight_smooth {hbar δ : ℝ} (hh : 0 < hbar) (hδ : 0 < δ) (j : ℕ) :
    ContDiff ℝ j (faceGreenSmoothWeight hbar δ) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hnear : ∀ᶠ k : Space3 in 𝓝 0, hbar * ‖k‖ < δ := by
      have hc : Continuous (fun k : Space3 => hbar * ‖k‖) := by fun_prop
      exact (hc.tendsto (0 : Space3)).eventually (eventually_lt_nhds (by simpa using hδ))
    filter_upwards [hnear] with k h
    rw [faceGreenSmoothWeight, faceGreenTransition_zero_lower hδ h.le, zero_mul]
  · have hh' : ContDiffAt ℝ j (fun k : Space3 => hbar * ‖k‖) k :=
      contDiffAt_const.mul (contDiffAt_norm ℝ hk)
    have ht : ContDiff ℝ j (faceGreenTransition δ) := by
      unfold faceGreenTransition
      exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
    exact (ht.contDiffAt.comp k hh').mul ((hh'.sqrt (mul_pos hh (norm_pos_iff.mpr hk)).ne').inv
      (Real.sqrt_pos.2 (mul_pos hh (norm_pos_iff.mpr hk))).ne')

private theorem faceGreenSmoothWeight_annular {hbar δ : ℝ} (hh : 0 < hbar) (hδ : 0 < δ)
    {w : Amp} (hw : Annular w) :
    Annular (weightAmp (faceGreenSmoothWeight hbar δ) w) := by
  have hm := (faceGreenSmoothWeight_smooth hh hδ 0).continuous.measurable
  refine ⟨(faceGreen_bounded_weight hm (by positivity)
    (ae_of_all _ (faceGreenSmoothWeight_bound hδ)) hw.1).1, ?_, ?_⟩
  · intro i j
    exact (Complex.ofRealCLM.contDiff.comp (faceGreenSmoothWeight_smooth hh hδ j)).mul (hw.2.1 i j)
  · obtain ⟨a, b, ha, hab, hs⟩ := hw.2.2
    refine ⟨a, b, ha, hab, fun k hk => ?_⟩
    simp [weightAmp, hs k hk]

private theorem faceGreenSmoothWeight_upper {hbar δ : ℝ} (hδ : 0 < δ) {w : Amp} :
    ∀ k, 1 - δ ≤ hbar * ‖k‖ → weightAmp (faceGreenSmoothWeight hbar δ) w k = 0 := by
  intro k hk
  simp [weightAmp, faceGreenSmoothWeight, faceGreenTransition_zero_upper hδ hk]

private theorem faceGreenSmoothWeight_positive {hbar δ : ℝ} (hδ : 0 < δ) {w : Amp} (hw : Amplitude w) :
    let u := weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) (weightAmp (faceGreenSmoothWeight hbar δ) w)
    Amplitude u ∧ normAmp u ≤ normAmp w := by
  let m (k : Space3) : ℝ := faceGreenTransition δ (hbar * ‖k‖)
  have hm : Measurable m := by
    unfold m faceGreenTransition
    exact (Real.smoothTransition.continuous.measurable.comp (by fun_prop)).mul
      (Real.smoothTransition.continuous.measurable.comp (by fun_prop))
  have hb : ∀ᵐ k ∂volume, |m k| ≤ 1 := ae_of_all _ fun k => by
    rw [abs_of_nonneg (faceGreenTransition_nonneg _ _)]
    exact faceGreenTransition_le _ _
  have he : weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) (weightAmp (faceGreenSmoothWeight hbar δ) w) =
      weightAmp m w := by
    funext k i
    let h := hbar * ‖k‖
    change (Real.sqrt h : ℂ) * ((↑(m k * (Real.sqrt h)⁻¹) : ℂ) * w k i) = (m k : ℂ) * w k i
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    by_cases hk : h ≤ δ
    · have hz : m k = 0 := faceGreenTransition_zero_lower hδ hk
      simp [hz]
    · have hs : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (hδ.trans (lt_of_not_ge hk))).ne'
      rw [← mul_assoc, mul_comm (m k : ℂ) ((Real.sqrt h : ℂ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  dsimp only
  rw [he]
  simpa only [one_mul] using faceGreen_bounded_weight hm zero_le_one hb hw

/-- Smooth annular screen tests detect the full screen norm of a
Lebesgue-L² amplitude. Testing the (i)-rotation gives the imaginary row. -/
theorem faceGreen_norm_of_smooth_tests {f : Amp} (hf : Amplitude f) {A : ℝ} (hA : 0 ≤ A)
    (hTest : ∀ w : Amp, Annular w → |(pairAmp w f).im| ≤ A * normAmp w) :
    normAmp f ≤ A := by
  let w := Complex.I • f
  have hw : Amplitude w := amplitude_smul _ hf
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha hClose using fun n => QG.Scalar.Fields.annular_approx_amp hw (hδ n)
  have hApprox : Tendsto (fun n => ampLp (a n)) atTop (𝓝 (ampLp w)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hw (ha n).1, ampLp_norm (amplitude_sub hw (ha n).1)]
    exact (hClose n).le
  have hPair := pair_tendsto (fun n => (ha n).1) (fun _ => hf) hw hf hApprox tendsto_const_nhds
  have hNorm : Tendsto (fun n => normAmp (a n)) atTop (𝓝 (normAmp w)) := by
    simpa only [ampLp_norm (ha _).1, ampLp_norm hw] using hApprox.norm
  have h := le_of_tendsto_of_tendsto ((Complex.continuous_im.tendsto _).comp hPair).abs
    (hNorm.const_mul A) (Eventually.of_forall fun n => hTest _ (ha n))
  change |(pairAmp (Complex.I • f) f).im| ≤ A * normAmp (Complex.I • f) at h
  rw [pair_smul_left, Complex.conj_I, pair_norm_sq hf, neg_mul, Complex.neg_im, Complex.I_mul_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, abs_neg, abs_of_nonneg (sq_nonneg _),
    ← ampLp_norm hw, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf] at h
  by_contra! hb
  exact (not_lt_of_ge h) (by rw [pow_two]; exact mul_lt_mul_of_pos_right hb (hA.trans_lt hb))

/-- The manuscript's smooth annular test estimate implies the negative
half-energy bound on the whole low band, including its endpoint at zero
in the almost-everywhere Lebesgue convention. -/
theorem faceGreen_lowWeight_of_smooth_tests {hbar : ℝ} (hh : 0 < hbar)
    {f : Amp} (hf : Amplitude f) {A : ℝ} (hA : 0 ≤ A)
    (hTest : ∀ u : Amp, Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      |(pairAmp u f).im| ≤ A * normAmp (weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) u)) :
    Amplitude (weightAmp (faceGreenLowWeight hbar) f) ∧
      normAmp (weightAmp (faceGreenLowWeight hbar) f) ≤ A := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let m (n : ℕ) := faceGreenSmoothWeight hbar (δ n)
  have hm (n : ℕ) : Measurable (m n) :=
    (faceGreenSmoothWeight_smooth hh (hδ n) 0).continuous.measurable
  have ha (n : ℕ) : Amplitude (weightAmp (m n) f) :=
    (faceGreen_bounded_weight (hm n) (by positivity)
      (ae_of_all _ (faceGreenSmoothWeight_bound (hδ n))) hf).1
  have hb (n : ℕ) : normAmp (weightAmp (m n) f) ≤ A := by
    apply faceGreen_norm_of_smooth_tests (ha n) hA
    intro w hw
    rw [← faceGreen_weight_pair]
    exact (hTest _ (faceGreenSmoothWeight_annular hh (hδ n) hw)
      ⟨1 - δ n, by linarith [hδ n], faceGreenSmoothWeight_upper (hδ n)⟩).trans
        (mul_le_mul_of_nonneg_left (faceGreenSmoothWeight_positive (hδ n) hw.1).2 hA)
  apply faceGreen_amplitude_of_ae_limit ha _
    (hf.2.mono fun k hk => screen_smul _ hk) _ hA tendsto_const_nhds hb
  · have hm' : Measurable (faceGreenLowWeight hbar) :=
      (Real.continuous_sqrt.measurable.inv.indicator measurableSet_Iio).comp (by fun_prop)
    change AEStronglyMeasurable (fun k => (faceGreenLowWeight hbar k : ℂ) • packFrame f k) volume
    exact (Complex.continuous_ofReal.measurable.comp hm').aestronglyMeasurable.smul
      (packFrame_memLp f hf).aestronglyMeasurable
  · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let t := hbar * ‖k‖
    have ht : 0 < t := mul_pos hh (norm_pos_iff.mpr hk)
    apply tendsto_const_nhds.congr'
    change ∀ᶠ n in atTop, (faceGreenLowWeight hbar k : ℂ) • packFrame f k =
      (m n k : ℂ) • packFrame f k
    by_cases hlow : t < 1
    · filter_upwards [hd.eventually (eventually_lt_nhds (half_pos ht)),
        hd.eventually (eventually_lt_nhds (half_pos (sub_pos.mpr hlow)))] with n hn hu
      have hl₁ : 1 ≤ (t - δ n) / δ n := (le_div_iff₀ (hδ n)).2 (by linarith)
      have hr₁ : 1 ≤ (1 - δ n - t) / δ n := (le_div_iff₀ (hδ n)).2 (by linarith)
      have he : faceGreenLowWeight hbar k = (Real.sqrt t)⁻¹ :=
        indicator_of_mem (mem_Iio.mpr hlow) _
      change (faceGreenLowWeight hbar k : ℂ) • packFrame f k =
        ((faceGreenTransition (δ n) t * (Real.sqrt t)⁻¹ : ℝ) : ℂ) • packFrame f k
      rw [he, faceGreenTransition, Real.smoothTransition.one_of_one_le hl₁,
        Real.smoothTransition.one_of_one_le hr₁, one_mul, one_mul]
    · refine Eventually.of_forall fun n => ?_
      have he : faceGreenLowWeight hbar k = 0 := indicator_of_notMem (show t ∉ Iio (1 : ℝ) from hlow) _
      change (faceGreenLowWeight hbar k : ℂ) • packFrame f k =
        ((faceGreenTransition (δ n) t * (Real.sqrt t)⁻¹ : ℝ) : ℂ) • packFrame f k
      rw [he, faceGreenTransition_zero_upper (hδ n) (by linarith [le_of_not_gt hlow, hδ n]), zero_mul]

end QG.Scalar.Laboratory
