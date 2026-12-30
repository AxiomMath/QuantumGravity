import QG.Scalar.Laboratory.Resets.ResetCoordinateRotation
import QG.Scalar.Laboratory.Resets.ResetCoordinateShear
import QG.Oscillator.Field
import QG.ScalarModel.Amplitudes

/-! The exact Fourier interchange on the finite Schrödinger oscillator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace SchwartzMap FourierTransform ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Geometry.PriorGaussian

open private translationFrequency translationFrequency_measurable fourier_translation
  from QG.Oscillator.Field

variable {n : ℕ}

private def configurationParity (n : ℕ) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  coordinateUnitary (LinearIsometryEquiv.neg ℝ)

private theorem configurationParity_ae (v : Osc n) :
    configurationParity n v =ᵐ[volume] fun x => v (-x) :=
  coordinateUnitary_ae _ v

private theorem configurationFourier_square (v : Osc n) : 𝓕 (𝓕 v) = configurationParity n v := by
  let F := Lp.fourierTransformₗᵢ (Coord n) ℂ
  change F (F v) = configurationParity n v
  apply (SchwartzMap.denseRange_toLpCLM (E := Coord n) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).induction_on
    (p := fun u => F (F u) = configurationParity n u) v
  · exact isClosed_eq (F.continuous.comp F.continuous) (configurationParity n).continuous
  intro f
  change 𝓕 (𝓕 (f.toLp 2 volume)) = configurationParity n (f.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hshift := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (f.coeFn_toLp 2 volume)
  filter_upwards [(𝓕 (𝓕 f)).coeFn_toLp 2 volume, hshift,
    configurationParity_ae (f.toLp 2 volume)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  calc
    _ = (𝓕⁻ (𝓕 f)) (-x) := by
      simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
        Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = _ := by rw [FourierTransform.fourierInv_fourier_eq]

private theorem configurationParity_translation (q : Coord n) (v : Osc n) :
    configurationParity n (translation q v) = translation (-q) (configurationParity n v) := by
  apply Lp.ext
  have hL := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (translation_apply q v)
  have hR := (measurePreserving_sub_right volume (-q)).quasiMeasurePreserving.ae
    (configurationParity_ae v)
  filter_upwards [configurationParity_ae (translation q v), hL,
    translation_apply (-q) (configurationParity n v), hR] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 1
  abel

private theorem configurationFourier_modulation (q : Coord n) (v : Osc n) :
    𝓕 (modulation (translationFrequency q) (translationFrequency_measurable q) v) =
      translation (-q) (𝓕 v) := by
  obtain ⟨u, rfl⟩ := (Lp.fourierTransformₗᵢ (Coord n) ℂ).surjective v
  change 𝓕 (modulation (translationFrequency q) (translationFrequency_measurable q) (𝓕 u)) =
    translation (-q) (𝓕 (𝓕 u))
  rw [← fourier_translation, configurationFourier_square, configurationFourier_square,
    configurationParity_translation]

private theorem weyl_fourier_decomp (h : ℝ) (hh : h ≠ 0) (q p : Coord n) (v : Osc n) :
    let a := (-(2 * Real.pi * h)⁻¹ : ℝ) • p
    weylCoord h q p v = cis (-⟪p,q⟫_ℝ / (2 * h)) •
      modulation (translationFrequency a) (translationFrequency_measurable a) (translation q v) := by
  intro a
  apply Lp.ext
  filter_upwards [weylCoord_apply h q p v, translation_apply q v,
    modulation_apply _ (translationFrequency_measurable a) (translation q v),
    Lp.coeFn_smul (cis (-⟪p,q⟫_ℝ / (2 * h)))
      (modulation _ (translationFrequency_measurable a) (translation q v))] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.smul_apply, h₃, h₂, smul_eq_mul, cis, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hφ : translationFrequency a x = ⟪p,x⟫_ℝ / h := by
    simp only [a, translationFrequency, real_inner_smul_left]
    field_simp [Real.pi_ne_zero, hh]
  rw [hφ, inner_sub_right, real_inner_smul_right]
  push_cast
  ring

/-- The standard Fourier unitary interchanges both Weyl quadratures with
their exact factors of `2πh` and the same midpoint phase. -/
theorem resetCoordinateFourier_weyl (h : ℝ) (hh : h ≠ 0) (q p : Coord n) (v : Osc n) :
    𝓕 (weylCoord h q p v) =
      weylCoord h ((2 * Real.pi * h)⁻¹ • p) (-(2 * Real.pi * h) • q) (𝓕 v) := by
  let a := (-(2 * Real.pi * h)⁻¹ : ℝ) • p
  let b := ((2 * Real.pi * h)⁻¹ : ℝ) • p
  let p' := (-(2 * Real.pi * h) : ℝ) • q
  have hab : -a = b := by simp only [a, b, neg_smul, neg_neg]
  change 𝓕 (weylCoord h q p v) = weylCoord h b p' (𝓕 v)
  rw [weyl_fourier_decomp h hh q p v, FourierTransform.fourier_smul,
    configurationFourier_modulation, hab, fourier_translation]
  apply Lp.ext
  have hshift := (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae
    (modulation_apply _ (translationFrequency_measurable q) (𝓕 v))
  filter_upwards [Lp.coeFn_smul (cis (-⟪p,q⟫_ℝ / (2 * h)))
    (translation b (modulation _ (translationFrequency_measurable q) (𝓕 v))),
    translation_apply b (modulation _ (translationFrequency_measurable q) (𝓕 v)),
    hshift, weylCoord_apply h b p' (𝓕 v)] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃, h₄, cis, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hφ : -⟪p,q⟫_ℝ / (2 * h) + translationFrequency q (x - b) =
      ⟪p', x - (2 : ℝ)⁻¹ • b⟫_ℝ / h := by
    simp only [b, p', translationFrequency, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p q]
    field_simp [Real.pi_ne_zero, hh]
    ring
  rw [← mul_add, ← Complex.ofReal_add, hφ]


private theorem resetExchangeScale_ne {h : ℝ} (hh : h ≠ 0) :
    (2 : ℝ) * Real.pi * h ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hh

private def resetExchangeScale (n : ℕ) {h : ℝ} (hh : h ≠ 0) : Coord n ≃L[ℝ] Coord n :=
  (LinearEquiv.smulOfNeZero ℝ (Coord n) (-(2 * Real.pi * h)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (resetExchangeScale_ne hh)))).toContinuousLinearEquiv

/-- The Fourier interchange in a fixed oscillator's Weyl units. -/
def resetCoordinateExchange (n : ℕ) {h : ℝ} (hh : h ≠ 0) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  (Lp.fourierTransformₗᵢ (Coord n) ℂ).trans (linearChange (resetExchangeScale n hh))

theorem resetCoordinateExchange_weyl {h : ℝ} (hh : h ≠ 0) (q p : Coord n) (v : Osc n) :
    resetCoordinateExchange n hh (weylCoord h q p v) =
      weylCoord h (-p) q (resetCoordinateExchange n hh v) := by
  let e := resetExchangeScale n hh
  let d := 2 * Real.pi * h
  have hd : d ≠ 0 := resetExchangeScale_ne hh
  change linearChange e (𝓕 (weylCoord h q p v)) =
    weylCoord h (-p) q (linearChange e (𝓕 v))
  rw [resetCoordinateFourier_weyl h hh, linearChange_weylCoord]
  change weylCoord h (e.symm (d⁻¹ • p)) (e.toContinuousLinearMap.adjoint (-d • q)) _ = _
  have hp : e.symm (d⁻¹ • p) = -p := by
    apply e.injective
    rw [e.apply_symm_apply]
    change _ = -d⁻¹ • -p
    simp only [smul_neg, neg_smul, neg_neg]
  have hr : e.toContinuousLinearMap.adjoint (-d • q) = q := by
    have he : e.toContinuousLinearMap = (-d⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Coord n) := by
      ext x i
      rfl
    rw [he]
    simp [ContinuousLinearMap.adjoint_id, smul_smul, hd]
  rw [hp, hr]

/-- The unitary interchange also maps the Schwartz core into itself. -/
theorem resetCoordinateExchangeSchwartz_toLp {h : ℝ} (hh : h ≠ 0) (v : 𝓢(Coord n, ℂ)) :
    (resetConfigurationSchwartz (resetExchangeScale n hh) (𝓕 v)).toLp 2 volume =
      resetCoordinateExchange n hh (v.toLp 2 volume) := by
  rw [resetConfigurationSchwartz_toLp]
  unfold resetCoordinateExchange
  simp only [LinearIsometryEquiv.trans_apply, ← SchwartzMap.toLp_fourier_eq]
  rfl

end QG.Scalar.Laboratory
