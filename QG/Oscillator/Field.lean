import QG.Oscillator.Schrodinger
import QG.Recognition.Stone
import Mathlib.Analysis.Fourier.LpSpace

/-! Character laws and the maximal Stone generators of the field lines. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal SchwartzMap FourierTransform

namespace QG.Oscillator

open ScalarModel Recognition

variable {n : ℕ}

private def translationFrequency (q : Coord n) (ξ : Coord n) : ℝ :=
  -2 * Real.pi * ⟪q, ξ⟫_ℝ

private theorem translationFrequency_measurable (q : Coord n) :
    Measurable (translationFrequency q) := by
  unfold translationFrequency
  fun_prop

private def translateTest (q : Coord n) : 𝓢(Coord n, ℂ) →L[ℂ] 𝓢(Coord n, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x => x - q)
    (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const q))
    (by simpa only [sub_eq_add_neg] using (isometry_add_right (-q)).antilipschitzWith)

private theorem translation_test (q : Coord n) (f : 𝓢(Coord n, ℂ)) :
    translation q (f.toLp 2 volume) = (translateTest q f).toLp 2 volume := by
  apply Lp.ext
  have shifted : ∀ᵐ x ∂volume, f.toLp 2 volume (x - q) = f (x - q) :=
    Filter.EventuallyEq.comp_tendsto (f.coeFn_toLp 2 volume)
      (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  filter_upwards [translation_apply q (f.toLp 2 volume), shifted,
    (translateTest q f).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

private theorem fourier_translateTest (q : Coord n) (f : 𝓢(Coord n, ℂ)) (ξ : Coord n) :
    𝓕 (translateTest q f) ξ =
      Complex.exp (Complex.I * (translationFrequency q ξ : ℂ)) * 𝓕 f ξ := by
  change 𝓕 ((⇑f) ∘ fun x => x - q) ξ =
    Complex.exp (Complex.I * (translationFrequency q ξ : ℂ)) * 𝓕 (⇑f) ξ
  simp only [sub_eq_add_neg]
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ (Coord n)) _ ξ = _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  change 𝐞 (⟪-q, ξ⟫_ℝ) • 𝓕 (⇑f) ξ = _
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_neg_left]
  congr 2
  simp only [translationFrequency, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private theorem fourier_translation (q : Coord n) (f : Osc n) :
    𝓕 (translation q f) =
      modulation (translationFrequency q) (translationFrequency_measurable q) (𝓕 f) := by
  let F := Lp.fourierTransformₗᵢ (Coord n) ℂ
  let M := modulation (translationFrequency q) (translationFrequency_measurable q)
  change F (translation q f) = M (F f)
  apply (SchwartzMap.denseRange_toLpCLM (E := Coord n) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => F (translation q v) = M (F v)) f
  · exact isClosed_eq (F.continuous.comp (translation q).continuous)
      (M.continuous.comp F.continuous)
  intro test
  change 𝓕 (translation q (test.toLp 2 volume)) = M (𝓕 (test.toLp 2 volume))
  rw [translation_test, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (translateTest q test)).coeFn_toLp 2 volume,
    modulation_apply _ (translationFrequency_measurable q) ((𝓕 test).toLp 2 volume),
    (𝓕 test).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, fourier_translateTest]

private def chirp (hbar : ℝ) (q p : Coord n) (x : Coord n) : ℝ :=
  let l := ⟪q, x⟫_ℝ / ⟪q, q⟫_ℝ
  (l * ⟪p, x⟫_ℝ - l ^ 2 * ⟪p, q⟫_ℝ / 2) / hbar

private theorem chirp_measurable (hbar : ℝ) (q p : Coord n) :
    Measurable (chirp hbar q p) := by
  unfold chirp
  fun_prop

private theorem chirp_sub (hbar : ℝ) (q p : Coord n) (hq : q ≠ 0) (t : ℝ) (x : Coord n) :
    chirp hbar q p x - chirp hbar q p (x - t • q) =
      ⟪t • p, x - (2 : ℝ)⁻¹ • (t • q)⟫_ℝ / hbar := by
  have hqq := (real_inner_self_pos.mpr hq).ne'
  have hl : ⟪q, x - t • q⟫_ℝ / ⟪q, q⟫_ℝ = ⟪q, x⟫_ℝ / ⟪q, q⟫_ℝ - t := by
    rw [inner_sub_right, real_inner_smul_right, sub_div, mul_div_cancel_right₀ _ hqq]
  unfold chirp
  dsimp only
  rw [hl]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left]
  ring

private theorem demodulate_weyl (hbar : ℝ) (q p : Coord n) (hq : q ≠ 0) (t : ℝ) (f : Osc n) :
    modulation (-chirp hbar q p) (chirp_measurable hbar q p).neg
      (weylCoord hbar (t • q) (t • p) f) =
    translation (t • q) (modulation (-chirp hbar q p) (chirp_measurable hbar q p).neg f) := by
  apply Lp.ext
  have shifted : ∀ᵐ x ∂volume,
      modulation (-chirp hbar q p) (chirp_measurable hbar q p).neg f (x - t • q) =
        Complex.exp (Complex.I * (-chirp hbar q p (x - t • q) : ℝ)) * f (x - t • q) :=
    Filter.EventuallyEq.comp_tendsto (modulation_apply _ (chirp_measurable hbar q p).neg f)
      (measurePreserving_sub_right volume (t • q)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [modulation_apply _ (chirp_measurable hbar q p).neg
    (weylCoord hbar (t • q) (t • p) f), weylCoord_apply hbar (t • q) (t • p) f,
    translation_apply (t • q)
      (modulation (-chirp hbar q p) (chirp_measurable hbar q p).neg f), shifted]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, ← mul_assoc, ← Complex.exp_add]
  simp only [Pi.neg_apply, ← chirp_sub hbar q p hq, ← mul_add, ← Complex.ofReal_add]
  rw [sub_eq_add_neg, neg_add_cancel_left]

private theorem weyl_line_diagonal (hbar : ℝ) (q p : Coord n) :
    ∃ (D : Osc n ≃ₗᵢ[ℂ] Osc n) (ω : Coord n → ℝ), ∃ hm : Measurable ω,
      ∀ (t : ℝ) (f : Osc n),
        D (weylCoord hbar (t • q) (t • p) f) =
          modulation (fun x => t * ω x) (measurable_const.mul hm) (D f) := by
  by_cases hq : q = 0
  · subst q
    refine ⟨LinearIsometryEquiv.refl ℂ _, fun x => ⟪p, x⟫_ℝ / hbar, by fun_prop, ?_⟩
    intro t f
    change weylCoord hbar (t • (0 : Coord n)) (t • p) f = modulation _ _ f
    apply Lp.ext
    filter_upwards [weylCoord_apply hbar (t • (0 : Coord n)) (t • p) f,
      modulation_apply (fun x => t * (⟪p, x⟫_ℝ / hbar)) (by fun_prop) f] with x h₁ h₂
    rw [h₂]
    simpa only [smul_zero, sub_zero, real_inner_smul_left, mul_div_assoc] using h₁
  · refine ⟨(modulation (-chirp hbar q p) (chirp_measurable hbar q p).neg).trans
        (Lp.fourierTransformₗᵢ (Coord n) ℂ), translationFrequency q,
        translationFrequency_measurable q, ?_⟩
    intro t f
    simp only [LinearIsometryEquiv.trans_apply, demodulate_weyl hbar q p hq]
    change 𝓕 (translation (t • q) _) = _
    rw [fourier_translation]
    have hscale : translationFrequency (t • q) = fun x => t * translationFrequency q x := by
      ext x
      simp only [translationFrequency, real_inner_smul_left]
      ring
    congr 1
    congr 1

private def frequencyLaw (ω : Coord n → ℝ) (f : Osc n) : Measure ℝ :=
  Measure.map ω (volume.withDensity fun x => ENNReal.ofReal (‖f x‖ ^ 2))

private theorem frequencyLaw_finite (ω : Coord n → ℝ) (f : Osc n) :
    IsFiniteMeasure (frequencyLaw ω f) := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg ‖f x‖)).mp
    hf.hasFiniteIntegral
  have := isFiniteMeasure_withDensity hfin.ne
  exact Measure.isFiniteMeasure_map _ ω

private theorem modulation_character (ω : Coord n → ℝ) (hm : Measurable ω) (f : Osc n) (t : ℝ) :
    ⟪f, modulation (fun x => t * ω x) (measurable_const.mul hm) f⟫_ℂ =
      ∫ e, wave t e ∂frequencyLaw ω f := by
  have hsq : AEMeasurable (fun x => ‖f x‖ ^ 2) volume :=
    (Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2
  rw [frequencyLaw, integral_map hm.aemeasurable (waveBB t).1.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hsq.ennreal_ofReal
      (.of_forall fun x => ENNReal.ofReal_lt_top) _, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modulation_apply (fun x => t * ω x) (measurable_const.mul hm) f] with x hx
  rw [hx, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
  rfl

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

private theorem disp_line_add (hh : 0 < hbar) (B : Resolution g s)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g + s)) (z : Label) (a b : ℝ) (v : H.E) :
    disp hh B U (a • z) (disp hh B U (b • z) v) = disp hh B U ((a + b) • z) v := by
  have hskew : B.skew (a • z) (b • z) = 0 := by
    simp only [Resolution.skew, Prod.smul_fst, Prod.smul_snd, project_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (B.project z.1), sub_self]
  rw [disp_weyl, hskew, add_smul]
  simp [phase]

/-- Each displacement line has a spectrum with the full Stone graph. -/
theorem disp_stone (hh : 0 < hbar) (B : Resolution g s)
    (U : H.E ≃ₗᵢ[ℂ] Osc (g + s)) (z : Label) :
    ∃ A : Spectrum H, Stone A (fun t => disp hh B U (t • z)) := by
  obtain ⟨D, ω, hω, hD⟩ := weyl_line_diagonal hbar (B.project z.1) (B.project z.2)
  let μ := fun v : H.E => frequencyLaw ω (D (U v))
  have ht : Total (id : H.E → H.E) := by
    rw [totalSpan, Set.range_id, Submodule.span_univ]
    exact dense_univ
  have hchar (v : H.E) (t : ℝ) : ⟪v, disp hh B U (t • z) v⟫_ℂ = ∫ e, wave t e ∂μ v := by
    rw [← (U.trans D).inner_map_map]
    simp only [LinearIsometryEquiv.trans_apply, disp, LinearIsometryEquiv.apply_symm_apply,
      Prod.smul_fst, Prod.smul_snd, project_smul, hD]
    exact modulation_character ω hω (D (U v)) t
  obtain ⟨A, _, hA⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines (fun t => disp hh B U (t • z)) (disp_line_add hh B U z)
    (μ := μ) ht (fun v => frequencyLaw_finite ω (D (U v))) hchar
  exact ⟨A, stoneOfGroup A hA⟩

end QG.Oscillator
