import QG.Scalar.Measurements.Area.Multipoles.DilationGram
import QG.ScalarModel.NullProfiles
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The pointwise dilation resolvent on real profiles and its canonical Fourier Gram. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal ContDiff SchwartzMap FourierTransform

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null

private abbrev pos : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)

private def lineDilationKernel (g : ℝ → ℝ) (t r : ℝ) : ℝ :=
  Real.exp (-t) * g (Real.exp t * r)

private def lineDilationResolvent (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t, lineDilationKernel g t r ∂pos

/-- The real dipole operation on the full zero-extended line. -/
def dipoleLine (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r - 2 * lineDilationResolvent g r

private theorem lineDilationKernel_integrable {g : ℝ → ℝ}
    (hc : Continuous g) (hg : Integrable g) :
    Integrable (Function.uncurry (lineDilationKernel g)) (pos.prod volume) := by
  have hcont : Continuous (Function.uncurry (lineDilationKernel g)) :=
    (Real.continuous_exp.comp continuous_fst.neg).mul
      (hc.comp ((Real.continuous_exp.comp continuous_fst).mul continuous_snd))
  refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun t => (hg.comp_mul_left' (Real.exp_ne_zero t)).const_mul (Real.exp (-t))
  · have hi : Integrable (fun t : ℝ => Real.exp (-2*t)) pos :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    apply (hi.mul_const (∫ r, ‖g r‖)).congr
    exact ae_of_all _ fun t => by
      change Real.exp (-2*t) * (∫ r, ‖g r‖) = ∫ r, ‖lineDilationKernel g t r‖
      simp only [lineDilationKernel, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun r => |g r|), ← Real.exp_neg,
        abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem lineDilationResolvent_integrable {g : ℝ → ℝ}
    (hc : Continuous g) (hg : Integrable g) : Integrable (lineDilationResolvent g) :=
  (lineDilationKernel_integrable hc hg).integral_prod_right

theorem dipoleLine_integrable {g : ℝ → ℝ} (hc : Continuous g)
    (hg : Integrable g) : Integrable (dipoleLine g) :=
  hg.sub ((lineDilationResolvent_integrable hc hg).const_mul 2)

private def wave (ξ r : ℝ) : ℂ := cis (-ξ*r)

private theorem wave_continuous (ξ : ℝ) : Continuous (wave ξ) := by
  unfold wave cis
  fun_prop

private theorem wave_norm (ξ r : ℝ) : ‖wave ξ r‖ = 1 := by
  unfold wave cis
  exact Complex.norm_exp_I_mul_ofReal _

private theorem wave_integrable {g : ℝ → ℝ} (hg : Integrable g) (ξ : ℝ) :
    Integrable (fun r => wave ξ r * (g r : ℂ)) := by
  refine hg.norm.mono' ((wave_continuous ξ).aestronglyMeasurable.mul
    (Complex.ofRealCLM.integrable_comp hg).aestronglyMeasurable) ?_
  exact ae_of_all _ fun r => by rw [norm_mul, wave_norm, one_mul, Complex.norm_real]

private theorem transform1_integrable_eq {g : ℝ → ℝ} (hg : Integrable g) (ξ : ℝ) :
    transform1 g ξ = (∫ r, wave ξ r * (g r : ℂ)) / Real.sqrt (2*Real.pi) := by
  exact ((intervalIntegral_tendsto_integral (wave_integrable hg ξ)
    tendsto_neg_atTop_atBot tendsto_id).div_const _).limUnder_eq

/-- The symmetric truncated Fourier transform has the usual Lebesgue
integral formula on integrable profiles. -/
theorem transform1_of_integrable {g : ℝ → ℝ} (hg : Integrable g) (ξ : ℝ) :
    transform1 g ξ = (∫ r, cis (-ξ*r) * (g r : ℂ)) / Real.sqrt (2*Real.pi) :=
  transform1_integrable_eq hg ξ

private theorem wave_dilation (g : ℝ → ℝ) (t ξ : ℝ) :
    (∫ r, wave ξ r * (lineDilationKernel g t r : ℂ)) =
      (Real.exp (-2*t) : ℂ) * ∫ r, wave (Real.exp (-t) * ξ) r * (g r : ℂ) := by
  let K : ℝ → ℂ := fun r => wave (Real.exp (-t) * ξ) r * (g r : ℂ)
  have he (r : ℝ) : wave ξ r = wave (Real.exp (-t) * ξ) (Real.exp t * r) := by
    unfold wave
    congr 1
    rw [show -(Real.exp (-t) * ξ) * (Real.exp t * r) =
      -(Real.exp (-t) * Real.exp t) * ξ * r by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  calc
    _ = (Real.exp (-t) : ℂ) * ∫ r, K (Real.exp t * r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change wave ξ r * (lineDilationKernel g t r : ℂ) = _
        rw [he, lineDilationKernel, Complex.ofReal_mul]
        dsimp [K]
        ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, ← Real.exp_neg, abs_of_pos (Real.exp_pos _),
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -t + -t = -2*t by ring]

private theorem transform1_resolvent {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (ξ : ℝ) : transform1 (lineDilationResolvent g) ξ =
      ∫ t, (Real.exp (-2*t) : ℂ) * transform1 g (Real.exp (-t) * ξ) ∂pos := by
  let F : ℝ × ℝ → ℂ := fun p => wave ξ p.2 * (lineDilationKernel g p.1 p.2 : ℂ)
  have hF : Integrable F (pos.prod volume) := by
    have hwave : Continuous (fun p : ℝ × ℝ => wave ξ p.2) :=
      (wave_continuous ξ).comp continuous_snd
    have hk := (lineDilationKernel_integrable hc hg)
    exact hk.norm.mono' (hwave.aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hk).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        change ‖F p‖ ≤ ‖lineDilationKernel g p.1 p.2‖
        simp only [F, norm_mul, wave_norm, one_mul, Complex.norm_real, le_rfl])
  rw [transform1_integrable_eq (lineDilationResolvent_integrable hc hg)]
  have hraw : (∫ r, wave ξ r * (lineDilationResolvent g r : ℂ)) =
      ∫ r, (∫ t, F (t,r) ∂pos) := by
    apply integral_congr_ae
    filter_upwards [(lineDilationKernel_integrable hc hg).prod_left_ae] with r hr
    have he := Complex.ofRealCLM.integral_comp_comm hr
    change (∫ t, (lineDilationKernel g t r : ℂ) ∂pos) = (lineDilationResolvent g r : ℂ) at he
    rw [← he, ← integral_const_mul]
  rw [hraw, ← integral_integral_swap hF, ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (∫ r, wave ξ r * (lineDilationKernel g t r : ℂ)) / _ =
      (Real.exp (-2*t) : ℂ) * transform1 g (Real.exp (-t) * ξ)
    rw [wave_dilation, transform1_integrable_eq hg, mul_div_assoc]

/-- Exact compatibility of the dipole operation with the canonical Fourier transform. -/
theorem transform1_dipoleLine {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (ξ : ℝ) : transform1 (dipoleLine g) ξ = positiveFrequencyDipole (transform1 g) ξ := by
  have hi := lineDilationResolvent_integrable hc hg
  rw [transform1_integrable_eq (dipoleLine_integrable hc hg), positiveFrequencyDipole,
    ← transform1_resolvent hc hg, transform1_integrable_eq hg, transform1_integrable_eq hi]
  have he (r : ℝ) : wave ξ r * (dipoleLine g r : ℂ) =
      wave ξ r * (g r : ℂ) - 2 * (wave ξ r * (lineDilationResolvent g r : ℂ)) := by
    unfold dipoleLine
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (wave_integrable hg ξ) ((wave_integrable hi ξ).const_mul 2),
    integral_const_mul, sub_div, mul_div_assoc]

/-- The positive-ray formula obtained by changing variables `x = r exp t`. -/
theorem dipoleLine_eq_ray (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    dipoleLine g r = g r - 2*r * ∫ x in Ioi r, g x / x^2 := by
  let f (x : ℝ) := g x / x^2
  have h : (∫ t, lineDilationKernel g t r ∂pos) = ∫ x in Ioi (1 : ℝ), r^2 * f (r*x) := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [lineDilationKernel, f, smul_eq_mul, Real.exp_neg]
    rw [mul_comm (Real.exp t) r]
    field_simp [hr.ne', Real.exp_ne_zero t]
  unfold dipoleLine lineDilationResolvent
  rw [h, integral_const_mul, integral_comp_mul_left_Ioi f 1 hr, mul_one, smul_eq_mul]
  field_simp [hr.ne']
  rfl

/-- For profiles vanishing above the rim, the full-ray primitive ends at the rim. -/
theorem dipoleLine_eq_rim {g : ℝ → ℝ} {r T : ℝ} (hr : 0 < r) (hrT : r ≤ T)
    (hT : ∀ x > T, g x = 0) :
    dipoleLine g r = g r - 2*r * ∫ x in r..T, g x / x^2 := by
  rw [dipoleLine_eq_ray g hr, intervalIntegral.integral_of_le hrT]
  have h : (∫ x in Ioi r, g x / x^2) = ∫ x in Ioc r T, g x / x^2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hx => hx.1)
    intro x hx
    have hxT : T < x := lt_of_not_ge fun hle => hx.2 ⟨hx.1, hle⟩
    rw [hT x hxT, zero_div]
  rw [h]

/-- Zero extension across the negative ray is preserved by the dilation. -/
theorem dipoleLine_of_nonpos {g : ℝ → ℝ} (h : ∀ r ≤ 0, g r = 0) {r : ℝ}
    (hr : r ≤ 0) : dipoleLine g r = 0 := by
  unfold dipoleLine lineDilationResolvent lineDilationKernel
  simp only [h r hr, h _ (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hr),
    mul_zero, integral_zero, sub_zero]

private def inverseFourierScale : ℝ ≃L[ℝ] ℝ where
  toFun x := (2 * Real.pi)⁻¹ * x
  invFun x := (2 * Real.pi) * x
  left_inv x := by
    change (2 * Real.pi) * ((2 * Real.pi)⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  right_inv x := by
    change (2 * Real.pi)⁻¹ * ((2 * Real.pi) * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul]
  map_add' x y := mul_add _ _ _
  map_smul' a x := by simp only [RingHom.id_apply, smul_eq_mul]; ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem transform1_schwartz {g : ℝ → ℝ} (hc : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : ∃ F : 𝓢(ℝ, ℂ), ⇑F = transform1 g := by
  let gc : ℝ → ℂ := Complex.ofRealCLM ∘ g
  have hgc : HasCompactSupport gc := hs.comp_left rfl
  let G : 𝓢(ℝ, ℂ) := hgc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hc)
  refine ⟨(Real.sqrt (2*Real.pi) : ℂ)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ inverseFourierScale (𝓕 G), ?_⟩
  ext ξ
  rw [transform1_integrable_eq (hc.continuous.integrable_of_hasCompactSupport hs)]
  change (Real.sqrt (2*Real.pi) : ℂ)⁻¹ * (𝓕 G) (inverseFourierScale ξ) = _
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, div_eq_mul_inv, mul_comm]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change Complex.exp ((↑(-2 * Real.pi * r * ((2*Real.pi)⁻¹ * ξ)) : ℂ) * Complex.I) *
      (g r : ℂ) = wave ξ r * (g r : ℂ)
    unfold wave cis
    congr 2
    rw [mul_comm Complex.I]
    congr 1
    field_simp [show (2*Real.pi : ℝ) ≠ 0 by positivity]

private theorem schwartz_logFrequency (F : 𝓢(ℝ, ℂ)) :
    Continuous (logFrequencyProfile F) ∧ MemLp (logFrequencyProfile F) 2 volume ∧
      ∃ M : ℝ, ∀ u, ‖logFrequencyProfile F u‖ ≤ M := by
  have hcont : Continuous (logFrequencyProfile F) :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).mul
      (F.continuous.comp Real.continuous_exp)
  refine ⟨hcont, ?_, (SchwartzMap.seminorm ℝ 1 0) F, ?_⟩
  · have hξ : IntegrableOn (fun ξ : ℝ => ξ * ‖F ξ‖^2) (Ioi 0) := by
      refine ((F.integrable_pow_mul volume 1).const_mul
        ((SchwartzMap.seminorm ℝ 0 0) F)).integrableOn.mono' (by fun_prop) ?_
      apply (ae_restrict_iff' measurableSet_Ioi).2
      exact ae_of_all _ fun ξ hξ => by
        have hξ₀ : 0 ≤ ξ := le_of_lt hξ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hξ₀ (sq_nonneg _)),
          pow_one, Real.norm_eq_abs, abs_of_nonneg hξ₀, pow_two]
        calc
          _ = ‖F ξ‖ * (ξ * ‖F ξ‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (F.norm_le_seminorm ℝ ξ)
            (mul_nonneg hξ₀ (norm_nonneg _))
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    have h := (integrable_comp_exp (fun ξ : ℝ => ξ * ‖F ξ‖^2)).2 hξ
    apply h.congr
    exact ae_of_all _ fun u => by
      simp only [logFrequencyProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), smul_eq_mul, pow_two]
      ring
  · intro u
    simpa only [logFrequencyProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), pow_one] using F.norm_pow_mul_le_seminorm ℝ 1 (Real.exp u)

/-- The transformed compact profile has finite squared norm for the measure `ξ dξ`. -/
theorem dipoleLine_weighted_integrable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) :
    IntegrableOn (fun ξ : ℝ => ξ * ‖transform1 (dipoleLine g) ξ‖^2) (Ioi 0) := by
  obtain ⟨G, hG⟩ := transform1_schwartz hg hs
  obtain ⟨hc, hm, M, hb⟩ := schwartz_logFrequency G
  rw [hG] at hc hm hb
  have he := positiveFrequencyDilation_cayley_ae hc hm M hb
  have hlog := (Lp.memLp _).ae_eq he
  apply (integrable_comp_exp (fun ξ : ℝ => ξ * ‖transform1 (dipoleLine g) ξ‖^2)).1
  have hi := (memLp_two_iff_integrable_sq_norm hlog.aestronglyMeasurable).1 hlog
  apply hi.congr
  exact ae_of_all _ fun u => by
    simp only [logFrequencyProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), smul_eq_mul, pow_two,
      transform1_dipoleLine hg.continuous (hg.continuous.integrable_of_hasCompactSupport hs)]
    ring

/-- Smooth compact real cone profiles retain their canonical positive-frequency
complex Gram under the full real dipole operation. No endpoint moment
condition is needed for this identity. -/
theorem dipoleLine_complex_gram {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hsg : HasCompactSupport g) (hsh : HasCompactSupport h) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      (conj (transform1 (dipoleLine g) ξ) * transform1 (dipoleLine h) ξ)) =
      ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 g ξ) * transform1 h ξ) := by
  obtain ⟨G, hG⟩ := transform1_schwartz hg hsg
  obtain ⟨H, hH⟩ := transform1_schwartz hh hsh
  obtain ⟨hcg, hmg, Mg, hbg⟩ := schwartz_logFrequency G
  obtain ⟨hch, hmh, Mh, hbh⟩ := schwartz_logFrequency H
  rw [hG] at hcg hmg hbg
  rw [hH] at hch hmh hbh
  simp_rw [transform1_dipoleLine hg.continuous (hg.continuous.integrable_of_hasCompactSupport hsg),
    transform1_dipoleLine hh.continuous (hh.continuous.integrable_of_hasCompactSupport hsh)]
  exact positiveFrequencyDipole_inner hcg hch hmg hmh Mg Mh hbg hbh

end QG.Scalar.Laboratory
