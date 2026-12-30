import QG.Scalar.Scattering.Radial.RadialPrincipalValue
import QG.Scalar.Scattering.Radial.RadialMultiplier

/-! Identification of the fixed-width Plancherel operator with the canonical
radial principal value on the Schwartz core. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ENNReal InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private theorem integral_fourierInv_pair_one {f : ℝ → ℂ}
    (hf : Integrable f) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, φ x * 𝓕⁻ f x) = ∫ ξ, (𝓕⁻ φ) ξ * f ξ := by
  have hcont : Continuous (fun z : ℝ × ℝ => ((-innerₗ ℝ) z.1) z.2) := by
    change Continuous (fun z : ℝ × ℝ => -⟪z.1, z.2⟫_ℝ)
    fun_prop
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf φ.integrable
  rw [hflip] at hs
  change (∫ ξ, 𝓕⁻ f ξ • φ ξ) = ∫ x, f x • 𝓕⁻ (⇑φ) x at hs
  simpa only [smul_eq_mul, mul_comm, SchwartzMap.fourierInv_coe] using hs

private theorem fourierInv_one_ae_eq_Lp {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hf₂.toLp f)
  have hbounded : (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.mpr hf).toLp :
      ℝ → ℂ) = 𝓕⁻ f := Real.Lp.fourierTransformInv_toLp _
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← hbounded]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ : ℝ → ℂ := Complex.ofRealCLM ∘ φ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hψ := Complex.ofRealCLM.contDiff.comp hφ
  let Ψ := hψc.toSchwartzMap hψ
  change (∫ x, Ψ x * 𝓕⁻ f x) = ∫ x, Ψ x * F x
  rw [integral_fourierInv_pair_one hf Ψ]
  calc
    (∫ ξ, (𝓕⁻ Ψ) ξ * f ξ) = ∫ ξ, (𝓕⁻ Ψ) ξ * hf₂.toLp f ξ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with ξ hξ
      rw [hξ]
    _ = ∫ x, Ψ x * F x := by
      have he := congrArg (fun T : TemperedDistribution ℝ ℂ => T Ψ)
        (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
      simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, F] using he

private theorem fourierInv_on_line (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ ξ, cis (2 * Real.pi * ξ * x) * f ξ := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  rw [show -2 * Real.pi * ξ * -x = 2 * Real.pi * ξ * x by ring,
    smul_eq_mul, cis, mul_comm Complex.I]

private theorem cis_radial_difference (x z ξ : ℝ) :
    cis (2 * Real.pi * ξ * (x - z)) - cis (2 * Real.pi * ξ * (x + z)) =
      ((-2 * Real.sin (2 * Real.pi * ξ * z) : ℝ) : ℂ) * Complex.I *
        cis (2 * Real.pi * ξ * x) := by
  have hadd (a b : ℝ) : cis (a + b) = cis a * cis b := by
    rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    rfl
  rw [show 2 * Real.pi * ξ * (x - z) = 2 * Real.pi * ξ * x + -(2 * Real.pi * ξ * z) by ring,
    show 2 * Real.pi * ξ * (x + z) = 2 * Real.pi * ξ * x + (2 * Real.pi * ξ * z) by ring,
    hadd, hadd, ← mul_sub]
  have ht (a : ℝ) : cis a = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
    rw [cis, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  rw [ht (-(2 * Real.pi * ξ * z)), ht (2 * Real.pi * ξ * z), Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private def foldSymbol (ϑ : Cutoff) (w r ξ : ℝ) : ℂ :=
  ((-2 / Real.pi * (ϑ.value r * Real.sin (2 * Real.pi * r * (w * ξ)) / r) : ℝ) : ℂ) * Complex.I

private theorem norm_foldSymbol_le (ϑ : Cutoff) (w r ξ : ℝ) :
    ‖foldSymbol ϑ w r ξ‖ ≤ |ϑ.value r| * (4 * |w| * |ξ|) := by
  by_cases hr : r = 0
  · subst r
    simpa [foldSymbol] using (show 0 ≤ |ϑ.value 0| * (4 * |w| * |ξ|) by positivity)
  have hπ := Real.pi_pos
  have hb := Real.abs_sin_le_abs (x := 2 * Real.pi * r * (w * ξ))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hπ] at hb
  rw [foldSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hπ,
    abs_div, abs_mul]
  apply (le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (abs_nonneg _))
    (by positivity)))
  have hr' := (abs_pos.mpr hr).ne'
  field_simp [hπ.ne', hr']
  ring_nf
  rfl

private theorem integrable_foldSymbol_prod (ϑ : Cutoff) (w x : ℝ) (F : 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℝ × ℝ => foldSymbol ϑ w z.1 z.2 *
      (cis (2 * Real.pi * z.2 * x) * F z.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  have hc : HasCompactSupport ϑ.value :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc
      (subset_closure.trans (ϑ.support.trans Ioo_subset_Icc_self))
  have hϑ : IntegrableOn (fun r => |ϑ.value r|) (Ioi 0) :=
    ((ϑ.smooth 0).continuous.integrable_of_hasCompactSupport hc).abs.integrableOn
  have hF : Integrable (fun ξ => 4 * |w| * (|ξ| * ‖F ξ‖)) := by
    apply Integrable.const_mul
    simpa only [pow_one, Real.norm_eq_abs] using F.integrable_pow_mul volume 1
  refine (hϑ.mul_prod hF).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have hm : Measurable (fun z : ℝ × ℝ => foldSymbol ϑ w z.1 z.2) := by
      unfold foldSymbol
      exact (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (((ϑ.smooth 0).continuous.measurable.comp measurable_fst).mul
          (by fun_prop) |>.div measurable_fst))).mul measurable_const
    exact (hm.mul (show Measurable (fun z : ℝ × ℝ => cis (2 * Real.pi * z.2 * x) * F z.2) from
      by unfold cis; fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, show ‖cis (2 * Real.pi * z.2 * x)‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact (mul_le_mul_of_nonneg_right (norm_foldSymbol_le ϑ w z.1 z.2) (norm_nonneg _)).trans_eq
      (by ring)

private theorem integral_foldSymbol (ϑ : Cutoff) (w ξ : ℝ) :
    (∫ r in Ioi (0 : ℝ), foldSymbol ϑ w r ξ) = radialMultiplier ϑ w ξ := by
  rw [radialMultiplier_eq_sine]
  unfold foldSymbol
  rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]

private theorem foldIntegral_eq_fourierInv (ϑ : Cutoff) (w : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ r in Ioi (0 : ℝ),
        (ϑ.value r / (Real.pi * r) : ℝ) • (f (x - w * r) - f (x + w * r))) =
      𝓕⁻ (fun ξ => radialMultiplier ϑ w ξ * (𝓕 f) ξ) x := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  have hinv : 𝓕⁻ (F : ℝ → ℂ) = f := by
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  calc
    _ = ∫ r in Ioi (0 : ℝ), ∫ ξ, foldSymbol ϑ w r ξ *
          (cis (2 * Real.pi * ξ * x) * F ξ) := by
      apply integral_congr_ae (Eventually.of_forall fun r => ?_)
      have hi (z : ℝ) : Integrable fun ξ => cis (2 * Real.pi * ξ * z) * F ξ := by
        apply F.integrable.norm.mono'
        · unfold cis
          fun_prop
        · exact Eventually.of_forall fun ξ => by
            rw [norm_mul, show ‖cis (2 * Real.pi * ξ * z)‖ = 1 from
              Complex.norm_exp_I_mul_ofReal _, one_mul]
      rw [← show 𝓕⁻ (F : ℝ → ℂ) (x - w * r) = f (x - w * r) by rw [hinv],
        ← show 𝓕⁻ (F : ℝ → ℂ) (x + w * r) = f (x + w * r) by rw [hinv],
        fourierInv_on_line, fourierInv_on_line, ← integral_sub (hi _) (hi _), ← integral_smul]
      apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rw [← sub_mul, cis_radial_difference, Complex.real_smul, foldSymbol]
      have he : 2 * Real.pi * ξ * (w * r) = 2 * Real.pi * r * (w * ξ) := by ring
      rw [he]
      push_cast
      by_cases hr : r = 0
      · simp [hr]
      field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    _ = ∫ ξ, ∫ r in Ioi (0 : ℝ), foldSymbol ϑ w r ξ *
          (cis (2 * Real.pi * ξ * x) * F ξ) :=
      integral_integral_swap (integrable_foldSymbol_prod ϑ w x F)
    _ = _ := by
      rw [fourierInv_on_line]
      apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rw [integral_mul_const, integral_foldSymbol]
      change _ = cis (2 * Real.pi * ξ * x) * (radialMultiplier ϑ w ξ * F ξ)
      ring

/-- For Schwartz inputs the constant-width Plancherel operator agrees almost
everywhere with the canonical log-mass principal value. -/
theorem radialFourierOperator_principal_on_schwartz (ϑ : Cutoff) {w : ℝ}
    (hw : 0 < w) (hw₁ : w ≤ 1) (f : 𝓢(ℝ, ℂ)) :
    ∀ᵐ x : ℝ ∂volume, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ (some w) x y : ℂ) * f y) (𝓝[>] 0) (𝓝 (radialFourierOperator ϑ w (f.toLp 2) x)) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  let G : ℝ → ℂ := fun ξ => radialMultiplier ϑ w ξ * F ξ
  have hm : Continuous G := (continuous_radialMultiplier ϑ w).mul F.continuous
  have hbound (ξ : ℝ) : ‖G ξ‖ ≤ radialMultiplierBound ϑ * ‖F ξ‖ := by
    dsimp only [G]
    rw [norm_mul]
    gcongr
    exact norm_radialMultiplier_le ϑ w ξ
  have hG : Integrable G := (F.integrable.norm.const_mul _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall hbound)
  have hG₂ : MemLp G 2 volume := (F.memLp 2 volume).of_le_mul hm.aestronglyMeasurable
    (Eventually.of_forall hbound)
  have he : (𝓕 (radialFourierOperator ϑ w (f.toLp 2)) : Lp ℂ 2 (volume : Measure ℝ)) =
      hG₂.toLp G := by
    apply Lp.ext
    have h := radialFourierOperator_fourier ϑ w (f.toLp 2)
    rw [SchwartzMap.toLp_fourier_eq] at h
    filter_upwards [h, F.coeFn_toLp 2 volume, hG₂.coeFn_toLp] with ξ hξ hFξ hGξ
    rw [hξ, hGξ]
    change radialMultiplier ϑ w ξ * (F.toLp 2 volume) ξ = radialMultiplier ϑ w ξ * F ξ
    rw [hFξ]
  have hc := congrArg (fun g : Lp ℂ 2 (volume : Measure ℝ) => 𝓕⁻ g) he
  rw [fourierInv_fourier_eq] at hc
  filter_upwards [fourierInv_one_ae_eq_Lp hG hG₂] with x hx
  have hf : DifferentiableAt ℝ f x := f.differentiable.differentiableAt
  have ht := tendsto_radial_principalValue_fold ϑ hw hw₁ x f.continuous hf.hasDerivAt
  rw [foldIntegral_eq_fourierInv] at ht
  change Tendsto _ _ (𝓝 (𝓕⁻ G x)) at ht
  rw [hc]
  simpa only [hx] using ht

end QG.Scalar.Scattering
