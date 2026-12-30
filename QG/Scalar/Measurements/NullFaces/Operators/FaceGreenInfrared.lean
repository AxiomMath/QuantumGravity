import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenWeightClosure

/-! Uniform low-energy duality, removal of the lower cutoff, and addition
of the bounded high-energy part on the original amplitude screen. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private theorem amplitude_of_pack {f : Amp} (hf : MemLp (packFrame f) 2 volume)
    (hs : ∀ᵐ k ∂volume, Screen k (f k)) : Amplitude f :=
  ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp' hf, hs⟩

/-- Pointwise fibre domination implies domination of the Lebesgue-L² norm. -/
theorem faceGreen_amplitude_of_majorant {E : Type*} [NormedAddCommGroup E]
    {f : Amp} (hf : AEStronglyMeasurable (packFrame f) volume)
    (hs : ∀ᵐ k ∂volume, Screen k (f k)) {g : Space3 → E} (hg : MemLp g 2 volume)
    (hDom : ∀ᵐ k ∂volume, ‖packFrame f k‖ ≤ ‖g k‖) :
    Amplitude f ∧ normAmp f ≤ ‖hg.toLp g‖ := by
  have hp := hg.mono hf hDom
  have ha := amplitude_of_pack hp hs
  refine ⟨ha, ?_⟩
  rw [← ampLp_norm ha, ampLp, dite_eq_left ha, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hDom)

set_option maxHeartbeats 1000000 in
/-- A measurable scalar weight controlled by a constant acts on all
screened amplitudes with that bound. -/
theorem faceGreen_bounded_weight {m : Space3 → ℝ} (hm : Measurable m)
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ᵐ k ∂volume, |m k| ≤ B)
    {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp m f) ∧ normAmp (weightAmp m f) ≤ B * normAmp f := by
  have hp := packFrame_memLp f hf
  have hg : MemLp (fun k => (B : ℂ) • packFrame f k) 2 volume := hp.const_smul (B : ℂ)
  refine (faceGreen_amplitude_of_majorant ?_ (hf.2.mono fun k hk => screen_smul (m k : ℂ) hk)
    hg ?_).imp_right fun h => h.trans_eq ?_
  · change AEStronglyMeasurable (fun k => (m k : ℂ) • packFrame f k) volume
    exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul hp.aestronglyMeasurable
  · filter_upwards [hBound] with k hk
    change ‖(m k : ℂ) • packFrame f k‖ ≤ ‖(B : ℂ) • packFrame f k‖
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  · rw [← ampLp_norm hf]
    have he : hg.toLp _ = (B : ℂ) • ampLp f := by
      apply Lp.ext
      rw [ampLp, dite_eq_left hf]
      filter_upwards [hg.coeFn_toLp, Lp.coeFn_smul (B : ℂ) (hp.toLp (packFrame f)),
        hp.coeFn_toLp] with k hk hs hpk
      rw [hk, hs, Pi.smul_apply, hpk]
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB]

/-- Real momentum multiplication is symmetric in the amplitude pairing. -/
theorem faceGreen_weight_pair (m : Space3 → ℝ) (w f : Amp) :
    pairAmp (weightAmp m w) f = pairAmp w (weightAmp m f) := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ac_rfl

/-- Negative half of physical energy on a positive lower annulus below
energy one. -/
def faceGreenLowAnnulus (hbar δ : ℝ) (k : Space3) : ℝ :=
  (Ico δ 1).indicator (fun h => (Real.sqrt h)⁻¹) (hbar * ‖k‖)

theorem faceGreen_lowAnnulus_valid {hbar δ : ℝ} (hδ : 0 < δ) {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp (faceGreenLowAnnulus hbar δ) f) := by
  apply (faceGreen_bounded_weight _ (inv_nonneg.mpr (Real.sqrt_nonneg δ)) _ hf).1
  · exact (Real.continuous_sqrt.measurable.inv.indicator measurableSet_Ico).comp (by fun_prop)
  · apply ae_of_all
    intro k
    by_cases hk : hbar * ‖k‖ ∈ Ico δ 1
    · rw [faceGreenLowAnnulus, indicator_of_mem hk, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.2 hδ) (Real.sqrt_le_sqrt hk.1)
    · simp [faceGreenLowAnnulus, hk, inv_nonneg.mpr (Real.sqrt_nonneg δ)]

/-- Positive half-energy cancels the negative half-energy multiplier
on each lower annulus with a constant independent of its lower edge. -/
theorem faceGreen_lowAnnulus_positiveWeight {hbar δ : ℝ} (hδ : 0 < δ)
    {w : Amp} (hw : Amplitude w) :
    let v := weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) (weightAmp (faceGreenLowAnnulus hbar δ) w)
    Amplitude v ∧ normAmp v ≤ normAmp w := by
  let m (k : Space3) : ℝ := (Ico δ 1).indicator (fun _ => 1) (hbar * ‖k‖)
  have hm : Measurable m := (measurable_const.indicator measurableSet_Ico).comp (by fun_prop)
  have hb : ∀ᵐ k ∂volume, |m k| ≤ 1 := by
    refine ae_of_all _ fun k => ?_
    by_cases hk : hbar * ‖k‖ ∈ Ico δ 1 <;> simp [m, hk]
  have he : weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) (weightAmp (faceGreenLowAnnulus hbar δ) w) =
      weightAmp m w := by
    funext k i
    let h := hbar * ‖k‖
    by_cases hk : h ∈ Ico δ 1
    · have hs : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (hδ.trans_le hk.1)).ne'
      change (Real.sqrt h : ℂ) * (((faceGreenLowAnnulus hbar δ k : ℝ) : ℂ) * w k i) = (m k : ℂ) * w k i
      have hq : faceGreenLowAnnulus hbar δ k = (Real.sqrt h)⁻¹ := indicator_of_mem hk _
      have hr : m k = 1 := indicator_of_mem hk _
      rw [hq, hr, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul]
    · have hq : faceGreenLowAnnulus hbar δ k = 0 := indicator_of_notMem hk _
      have hr : m k = 0 := indicator_of_notMem hk _
      simp [weightAmp, hq, hr]
  dsimp only
  rw [he]
  simpa only [one_mul] using faceGreen_bounded_weight hm zero_le_one hb hw

/-- A uniform real Green pairing bound on the annular probes yields the
negative half-energy norm bound on that annulus, with the same constant. -/
theorem faceGreen_lowAnnulus_dual {hbar δ : ℝ} (hδ : 0 < δ) {f : Amp} (hf : Amplitude f)
    {A : ℝ} (hA : 0 ≤ A)
    (hTest : ∀ w : Amp, Amplitude w →
      |(pairAmp (weightAmp (faceGreenLowAnnulus hbar δ) w) f).im| ≤ A * normAmp w) :
    normAmp (weightAmp (faceGreenLowAnnulus hbar δ) f) ≤ A := by
  let y := weightAmp (faceGreenLowAnnulus hbar δ) f
  have hy : Amplitude y := faceGreen_lowAnnulus_valid hδ hf
  have h := hTest (Complex.I • y) (amplitude_smul _ hy)
  rw [faceGreen_weight_pair, pair_smul_left, Complex.conj_I, pair_norm_sq hy] at h
  rw [neg_mul, Complex.neg_im, Complex.I_mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
    abs_neg, abs_of_nonneg (sq_nonneg _)] at h
  have hnorm : normAmp (Complex.I • y) = normAmp y := by
    rw [← ampLp_norm (amplitude_smul _ hy), ampLp_smul _ hy, norm_smul,
      Complex.norm_I, one_mul, ampLp_norm hy]
  rw [hnorm] at h
  have hn : 0 ≤ normAmp y := Real.sqrt_nonneg _
  by_contra! h'
  exact (not_lt_of_ge h) (by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right h' (hA.trans_lt h'))

/-- The full negative half-energy weight below energy one. -/
def faceGreenLowWeight (hbar : ℝ) (k : Space3) : ℝ :=
  (Iio 1).indicator (fun h => (Real.sqrt h)⁻¹) (hbar * ‖k‖)

/-- Exhaust the punctured low-energy ball with positive lower annuli.
The same upper bound applies at the limit. -/
theorem faceGreen_lowWeight_of_annuli {hbar : ℝ} (hh : 0 < hbar)
    {f : Amp} (hf : Amplitude f) {A : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ δ, 0 < δ → normAmp (weightAmp (faceGreenLowAnnulus hbar δ) f) ≤ A) :
    Amplitude (weightAmp (faceGreenLowWeight hbar) f) ∧
      normAmp (weightAmp (faceGreenLowWeight hbar) f) ≤ A := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Measurable (faceGreenLowWeight hbar) :=
    (Real.continuous_sqrt.measurable.inv.indicator measurableSet_Iio).comp (by fun_prop)
  apply faceGreen_amplitude_of_ae_limit (fun n => faceGreen_lowAnnulus_valid (hδ n) hf)
    _ (hf.2.mono fun k hk => screen_smul _ hk) _ hA tendsto_const_nhds
    (fun n => hBound _ (hδ n))
  · change AEStronglyMeasurable (fun k => (faceGreenLowWeight hbar k : ℂ) • packFrame f k) volume
    exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul
        (packFrame_memLp f hf).aestronglyMeasurable
  · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    apply tendsto_const_nhds.congr'
    filter_upwards [hd.eventually (eventually_lt_nhds (mul_pos hh (norm_pos_iff.mpr hk)))] with n hn
    change (faceGreenLowWeight hbar k : ℂ) • packFrame f k =
      (faceGreenLowAnnulus hbar (δ n) k : ℂ) • packFrame f k
    by_cases hlow : hbar * ‖k‖ < 1
    · have hmem : hbar * ‖k‖ ∈ Ico (δ n) 1 := ⟨hn.le, hlow⟩
      simp only [faceGreenLowAnnulus, faceGreenLowWeight, indicator_of_mem hmem,
        indicator_of_mem (mem_Iio.mpr hlow)]
    · have hnot : hbar * ‖k‖ ∉ Ico (δ n) 1 := fun h => hlow h.2
      simp only [faceGreenLowAnnulus, faceGreenLowWeight, indicator_of_notMem hnot,
        indicator_of_notMem (fun h : hbar * ‖k‖ ∈ Iio 1 => hlow h)]

/-- The screened amplitude norm obeys the triangle inequality. -/
theorem faceGreen_amplitude_triangle {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f + g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

/-- Add the high-energy tail using the bound of one above energy one. -/
theorem faceGreen_inverseWeight_of_low {hbar : ℝ} {f : Amp} (hf : Amplitude f)
    {A : ℝ} (hLow : Amplitude (weightAmp (faceGreenLowWeight hbar) f) ∧
      normAmp (weightAmp (faceGreenLowWeight hbar) f) ≤ A) :
    Amplitude (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f) ∧
      normAmp (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f) ≤ normAmp f + A := by
  let m (k : Space3) : ℝ := (Ici 1).indicator (fun h => (Real.sqrt h)⁻¹) (hbar * ‖k‖)
  have hm : Measurable m :=
    (Real.continuous_sqrt.measurable.inv.indicator measurableSet_Ici).comp (by fun_prop)
  have hBound : ∀ᵐ k ∂volume, |m k| ≤ 1 := by
    apply ae_of_all
    intro k
    change |(Ici 1).indicator (fun h => (Real.sqrt h)⁻¹) (hbar * ‖k‖)| ≤ 1
    by_cases hk : hbar * ‖k‖ ∈ Ici 1
    · rw [indicator_of_mem hk, abs_of_nonneg (by positivity)]
      have hs : 1 ≤ Real.sqrt (hbar * ‖k‖) := by simpa using Real.sqrt_le_sqrt hk
      exact inv_le_one_of_one_le₀ hs
    · rw [indicator_of_notMem hk]
      norm_num
  obtain ⟨hHigh, hNorm⟩ := faceGreen_bounded_weight hm zero_le_one hBound hf
  have he : weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f =
      weightAmp m f + weightAmp (faceGreenLowWeight hbar) f := by
    funext k i
    by_cases hk : hbar * ‖k‖ < 1
    · simp [m, faceGreenLowWeight, weightAmp, hk, not_le.mpr hk]
    · simp [m, faceGreenLowWeight, weightAmp, hk, le_of_not_gt hk]
  rw [he]
  exact ⟨amplitude_add hHigh hLow.1,
    (faceGreen_amplitude_triangle hHigh hLow.1).trans (by simpa using add_le_add hNorm hLow.2)⟩

/-- Add the identity to the inverse half-energy weight. -/
theorem faceGreen_continuousWeight_of_inverse {hbar : ℝ} {f : Amp} (hf : Amplitude f)
    {A : ℝ} (hInv : Amplitude (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f) ∧
      normAmp (weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f) ≤ A) :
    Amplitude (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f) ≤ normAmp f + A := by
  have he : weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f =
      f + weightAmp (fun k => (Real.sqrt (hbar * ‖k‖))⁻¹) f := by
    funext k i
    simp [weightAmp, add_mul]
  rw [he]
  exact ⟨amplitude_add hf hInv.1, (faceGreen_amplitude_triangle hf hInv.1).trans
    (add_le_add_right hInv.2 _)⟩

/-- Add the high-energy tail and the identity to the low-energy estimate. -/
theorem faceGreen_continuousWeight_of_low {hbar : ℝ} {f : Amp} (hf : Amplitude f)
    {A : ℝ} (hLow : Amplitude (weightAmp (faceGreenLowWeight hbar) f) ∧
      normAmp (weightAmp (faceGreenLowWeight hbar) f) ≤ A) :
    Amplitude (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f) ≤ 2 * normAmp f + A := by
  simpa only [two_mul, add_assoc] using
    faceGreen_continuousWeight_of_inverse hf (faceGreen_inverseWeight_of_low hf hLow)

end QG.Scalar.Laboratory
