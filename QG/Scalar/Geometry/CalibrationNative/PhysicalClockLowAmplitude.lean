import QG.Scalar.Geometry.CalibrationNative.NativeLowDual
import QG.Scalar.Geometry.Flow.WordNorm

/-! Infrared amplitude estimates on the entire physical screen. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate ContDiff

namespace QG.Scalar.Geometry

open ScalarModel Boson
open ScalarModel.BH (units)
open private annular_weight from QG.Scalar.Fields.Reconstruction.ReadingBasis

private def ampDensity (f : Amp) (k : Space3) : ℝ :=
  ∑ i, ‖f k i‖ ^ 2

private theorem ampDensity_integrable {f : Amp} (hf : Amplitude f) :
    Integrable (ampDensity f) :=
  integrable_finsetSum _ (fun i _ => (hf.1 i).integrable_norm_pow (by decide))

private theorem normAmp_eq_integral_density {f : Amp} (hf : Amplitude f) :
    normAmp f = Real.sqrt (∫ k, ampDensity f k) := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hf hf)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [ampDensity, RCLike.re_eq_complex_re, Complex.re_sum,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem weighted_amp_of_bound {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, |w k| ≤ C) :
    Amplitude (weightedAmp f w) := by
  refine ⟨fun i => ?_, hf.2.mono fun k hk => screen_smul (w k : ℂ) hk⟩
  change MemLp (fun k => (w k : ℂ) * f k i) 2 volume
  refine ((hf.1 i).const_smul (C : ℂ)).mono
    ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable.mul
      (hf.1 i).aestronglyMeasurable) (.of_forall fun k => ?_)
  change ‖(w k : ℂ) * f k i‖ ≤ ‖(C : ℂ) * f k i‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

private theorem ampDensity_weighted (f : Amp) (w : Space3 → ℝ) (k : Space3) :
    ampDensity (weightedAmp f w) k = |w k| ^ 2 * ampDensity f k := by
  simp only [ampDensity, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    Finset.mul_sum]

private theorem normAmp_weighted_le {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ}
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, |w k| ≤ C) :
    normAmp (weightedAmp f w) ≤ C * normAmp f := by
  rw [normAmp_eq_integral_density (weighted_amp_of_bound hf hw hC h),
    normAmp_eq_integral_density hf, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _),
    ← integral_const_mul]
  apply Real.sqrt_le_sqrt
  refine integral_mono (ampDensity_integrable (weighted_amp_of_bound hf hw hC h))
    ((ampDensity_integrable hf).const_mul (C^2)) (fun k => ?_)
  rw [ampDensity_weighted]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h k) 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem weighted_amp_pair (w : Space3 → ℝ) (f g : Amp) :
    pairAmp (weightedAmp f w) g = pairAmp f (weightedAmp g w) := by
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  change conj ((w k : ℂ) * f k i) * g k i = conj (f k i) * ((w k : ℂ) * g k i)
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- The sharp frequency truncation of the original full Fourier amplitude. -/
def lowAmplitude (ρ : ℝ) (f : Amp) : Amp :=
  {k : Space3 | ‖k‖ < ρ}.indicator f

private theorem lowAmplitude_eq_weighted (ρ : ℝ) (f : Amp) :
    lowAmplitude ρ f = weightedAmp f ({k : Space3 | ‖k‖ < ρ}.indicator (fun _ => 1)) := by
  funext k
  by_cases hk : ‖k‖ < ρ
  · simp [lowAmplitude, weightedAmp, hk]
  · simp [lowAmplitude, weightedAmp, hk]

theorem lowAmplitude_valid (ρ : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (lowAmplitude ρ f) := by
  rw [lowAmplitude_eq_weighted]
  apply weighted_amp_of_bound hf ((measurable_const).indicator
    (measurableSet_lt measurable_norm measurable_const)) (by norm_num : 0 ≤ (1 : ℝ))
  intro k
  by_cases hk : ‖k‖ < ρ <;> simp [hk]

/-- Annular readings on a strict ball detect the full scalar and tensor
amplitude on that ball in Lebesgue L². -/
theorem normAmp_lowAmplitude_le_of_annular_im_bound {f : Amp} (hf : Amplitude f)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (h : ∀ v, Annular v → (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
      |(pairAmp f v).im| ≤ M * normAmp v) :
    normAmp (lowAmplitude ρ f) ≤ M := by
  let U := {k : Space3 | 0 < ‖k‖ ∧ ‖k‖ < ρ}
  let r (n : ℕ) := ρ / (n + 3 : ℝ)
  let K (n : ℕ) := {k : Space3 | r n ≤ ‖k‖ ∧ ‖k‖ ≤ ρ - r n}
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hK (n : ℕ) : IsClosed (K n) := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hKU (n : ℕ) : K n ⊆ U :=
    fun k hk => ⟨(hr n).trans_le hk.1, by linarith [hk.2, hr n]⟩
  choose χ hχ hχRange hχSupport hχOne using
    fun n => exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU (hK n) (hKU n)
  have hχAbs (n : ℕ) (k : Space3) : |χ n k| ≤ 1 := by
    have hUnit := hχRange n ⟨k,rfl⟩
    exact (abs_of_nonneg hUnit.1).trans_le hUnit.2
  have hOff (n : ℕ) {k : Space3} (hk : ρ ≤ ‖k‖) : χ n k = 0 := by
    by_contra hn
    have hm : k ∈ Function.support (χ n) := hn
    rw [hχSupport n] at hm
    exact (not_lt_of_ge hk) hm.2
  let fχ (n : ℕ) := weightedAmp f (χ n)
  have hValid (n : ℕ) : Amplitude (fχ n) := weighted_amp_of_bound hf
    (hχ n).continuous.measurable zero_le_one (hχAbs n)
  have hBound (n : ℕ) : normAmp (fχ n) ≤ M := by
    apply normAmp_le_of_annular_im_bound (hValid n) hM
    intro v hv
    rw [show fχ n = weightedAmp f (χ n) from rfl, weighted_amp_pair]
    have hv' : Annular (weightedAmp v (χ n)) :=
      annular_weight hv (fun m => (hχ n).of_le (WithTop.coe_le_coe.mpr le_top))
    have hLow (k : Space3) (hk : ρ ≤ ‖k‖) : weightedAmp v (χ n) k = 0 := by
      simp [weightedAmp, hOff n hk]
    exact (h _ hv' hLow).trans (mul_le_mul_of_nonneg_left
      ((normAmp_weighted_le hv.1 (hχ n).continuous.measurable zero_le_one (hχAbs n)).trans_eq
        (one_mul _)) hM)
  have hrLim : Tendsto r atTop (𝓝 0) := by
    have hDen : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [r, div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul ρ
  have hEq : ∀ᵐ k ∂volume, ∀ᶠ n in atTop, fχ n k = lowAmplitude ρ f k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    by_cases hkn : ‖k‖ < ρ
    · have hne : ∀ᶠ n in atTop, r n < min ‖k‖ (ρ - ‖k‖) :=
        hrLim.eventually (Iio_mem_nhds (lt_min (norm_pos_iff.mpr hk) (sub_pos.mpr hkn)))
      filter_upwards [hne] with n hn
      have hkK : k ∈ K n := ⟨(hn.trans_le (min_le_left _ _)).le,
        by linarith [hn.trans_le (min_le_right ‖k‖ (ρ - ‖k‖))]⟩
      simp [fχ, weightedAmp, (hχOne n k).mp hkK, lowAmplitude, hkn]
    · exact .of_forall fun n => by
        simp [fχ, weightedAmp, hOff n (le_of_not_gt hkn), lowAmplitude, hkn]
  have hLim : Tendsto (fun n => ∫ k, ampDensity (fχ n) k) atTop
      (𝓝 (∫ k, ampDensity (lowAmplitude ρ f) k)) := by
    refine tendsto_integral_of_dominated_convergence (ampDensity f)
      (fun n => (ampDensity_integrable (hValid n)).aestronglyMeasurable)
      (ampDensity_integrable hf) ?_ ?_
    · intro n
      filter_upwards with k
      rw [ampDensity_weighted, norm_mul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (show 0 ≤ ampDensity f k from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
      exact (pow_le_pow_left₀ (abs_nonneg _) (hχAbs n k) 2).trans_eq (one_pow _)
    · exact hEq.mono fun k hk => tendsto_const_nhds.congr'
        (hk.mono fun n hn => congrArg (fun g : Component → ℂ => ∑ i, ‖g i‖ ^ 2) hn.symm)
  rw [normAmp_eq_integral_density (lowAmplitude_valid ρ hf)]
  exact le_of_tendsto ((Real.continuous_sqrt.continuousAt.tendsto.comp hLim).congr'
    (.of_forall fun n => (normAmp_eq_integral_density (hValid n)).symm)) (.of_forall hBound)

private theorem normAmp_add_le {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f + g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

/-- The full low-frequency launch mass tends to zero with the ball radius. -/
theorem normAmp_lowAmplitude_tendsto_zero {f : Amp} (hf : Amplitude f) :
    Tendsto (fun ρ => normAmp (lowAmplitude ρ f)) (𝓝 0) (𝓝 0) := by
  have hLim : Tendsto (fun ρ => ∫ k, ampDensity (lowAmplitude ρ f) k) (𝓝 0) (𝓝 0) := by
    have hZero : (∫ _ : Space3, (0 : ℝ)) = 0 := integral_zero Space3 ℝ
    conv_rhs => rw [← hZero]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun ρ k =>
      ampDensity (lowAmplitude ρ f) k) (f := fun _ : Space3 => (0 : ℝ)) (ampDensity f) ?_ ?_ ?_ ?_
    · exact .of_forall fun ρ => (ampDensity_integrable (lowAmplitude_valid ρ hf)).aestronglyMeasurable
    · refine .of_forall fun ρ => .of_forall fun k => ?_
      by_cases hk : k ∈ {k : Space3 | ‖k‖ < ρ}
      · have he : lowAmplitude ρ f k = f k := indicator_of_mem hk _
        simpa only [ampDensity, he] using
          (Real.norm_of_nonneg (show 0 ≤ ampDensity f k from
            Finset.sum_nonneg fun _ _ => sq_nonneg _)).le
      · have he : lowAmplitude ρ f k = 0 := indicator_of_notMem hk _
        simp only [ampDensity, he, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact ampDensity_integrable hf
    · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝 0) (𝓝 0)).congr'
      filter_upwards [Iio_mem_nhds (norm_pos_iff.mpr hk)] with ρ hρ
      have hNot : k ∉ {x : Space3 | ‖x‖ < ρ} :=
        not_lt_of_ge (show ρ < ‖k‖ from hρ).le
      have he : lowAmplitude ρ f k = 0 := indicator_of_notMem hNot f
      simp [ampDensity, he]
  conv_rhs => rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hLim).congr'
    (.of_forall fun ρ => (normAmp_eq_integral_density (lowAmplitude_valid ρ hf)).symm)

/-- A bound on the deep infrared readings controls the low-frequency
amplitude increment on a full closed time interval. -/
theorem normAmp_lowAmplitude_increment_le_of_annular_derivative {B ρ η : ℝ}
    {f : ℝ → Amp} (hρ : 0 < ρ) (hη : 0 ≤ η) (hf : ∀ t ∈ Icc 0 B, Amplitude (f t))
    (hD : ∀ t ∈ Icc 0 B, ∀ v, Annular v → (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
      ∃ d : ℝ, HasDerivWithinAt (fun u => 2 * (pairAmp (f u) v).im) d (Icc 0 B) t ∧
        |d| ≤ η * normAmp v)
    {t : ℝ} (ht : t ∈ Icc 0 B) :
    normAmp (lowAmplitude ρ (f t - f 0)) ≤ η * t / 2 := by
  have hf0 := hf 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hft := hf t ht
  refine normAmp_lowAmplitude_le_of_annular_im_bound (amplitude_sub hft hf0) hρ
    (div_nonneg (mul_nonneg hη ht.1) (by norm_num)) ?_
  intro v hv hlow
  let read (u : ℝ) := 2 * (pairAmp (f u) v).im
  have hAll (u : ℝ) : ∃ d : ℝ, u ∈ Icc 0 B →
      HasDerivWithinAt read d (Icc 0 B) u ∧ |d| ≤ η * normAmp v := by
    by_cases hu : u ∈ Icc 0 B
    · obtain ⟨d, hd, hp⟩ := hD u hu v hv hlow
      exact ⟨d, fun _ => ⟨hd, hp⟩⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose d hrow using hAll
  have hread := norm_image_sub_le_of_norm_deriv_le_segment' (f := read) (f' := d)
    (fun u hu => (hrow u hu).1) (fun u hu => by
      rw [Real.norm_eq_abs]
      exact (hrow u (Ico_subset_Icc_self hu)).2) t ht
  have hsub : (pairAmp (f t - f 0) v).im =
      (pairAmp (f t) v).im - (pairAmp (f 0) v).im := by
    rw [← ampLp_inner (amplitude_sub hft hf0) hv.1, ampLp_sub hft hf0,
      inner_sub_left, Complex.sub_im, ampLp_inner hft hv.1, ampLp_inner hf0 hv.1]
  change ‖2 * (pairAmp (f t) v).im - 2 * (pairAmp (f 0) v).im‖ ≤
    (η * normAmp v) * (t - 0) at hread
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    sub_zero, ← hsub] at hread
  linarith only [hread]

/-- Only the fitted amplitude on the low ball and the energy error above
it are needed to bound the excess of the full fitted occupation norm. -/
theorem normAmp_toAmp_le_reference_add_low_add_energy {y z : Amp}
    (hy : Amplitude y) (hz : Amplitude z)
    (hyA : Amplitude (toAmp units y)) (hzA : Amplitude (toAmp units z))
    {ρ : ℝ} (hρ : 0 < ρ) :
    normAmp (toAmp units y) ≤ normAmp (toAmp units z) +
      normAmp (lowAmplitude ρ (toAmp units y)) +
      (Real.sqrt (units.hbar * ρ))⁻¹ * normAmp (y - z) := by
  let U := {k : Space3 | ‖k‖ < ρ}
  let w := Uᶜ.indicator (fun _ => (1 : ℝ))
  let a := Uᶜ.indicator (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  have hU : MeasurableSet U := measurableSet_lt measurable_norm measurable_const
  have hw : Measurable w := measurable_const.indicator hU.compl
  have ha : Measurable a := by
    apply Measurable.indicator _ hU.compl
    fun_prop
  have hw₁ (k : Space3) : |w k| ≤ 1 := by
    by_cases hk : ‖k‖ < ρ <;> simp [w, U, hk]
  have hA (k : Space3) : |a k| ≤ (Real.sqrt (units.hbar * ρ))⁻¹ := by
    by_cases hk : ‖k‖ < ρ
    · simp only [a, U, mem_compl_iff, mem_ofPred_eq, hk, not_true_eq_false, not_false_eq_true,
        indicator_of_notMem, abs_zero]
      positivity
    · simp only [a, U, mem_compl_iff, mem_ofPred_eq, hk, not_false_eq_true, indicator_of_mem,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos units.quantum hρ))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_gt hk) units.quantum.le))
  have hSplit : toAmp units y = lowAmplitude ρ (toAmp units y) +
      (weightedAmp (toAmp units z) w + weightedAmp (y - z) a) := by
    funext k i
    by_cases hk : ‖k‖ < ρ
    · simp [lowAmplitude, weightedAmp, w, a, U, hk]
    · simp [lowAmplitude, toAmp, weightedAmp, w, a, U, hk, smul_sub]
  have hzW := weighted_amp_of_bound hzA hw zero_le_one hw₁
  have hDiff := amplitude_sub hy hz
  have hDiffA := weighted_amp_of_bound hDiff ha
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) hA
  calc
    _ ≤ normAmp (lowAmplitude ρ (toAmp units y)) +
        normAmp (weightedAmp (toAmp units z) w + weightedAmp (y - z) a) := by
      nth_rw 1 [hSplit]
      exact normAmp_add_le (lowAmplitude_valid ρ hyA) (amplitude_add hzW hDiffA)
    _ ≤ _ := by
      have hSum := normAmp_add_le hzW hDiffA
      have hReference := normAmp_weighted_le hzA hw zero_le_one hw₁
      rw [one_mul] at hReference
      have hError := normAmp_weighted_le hDiff ha (inv_nonneg.mpr (Real.sqrt_nonneg _)) hA
      linarith only [hSum, hReference, hError]

end QG.Scalar.Geometry
