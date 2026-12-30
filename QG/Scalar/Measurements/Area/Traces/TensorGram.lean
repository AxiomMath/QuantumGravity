import QG.Scalar.Measurements.Area.Traces.RadialEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The tensor primitive acts on the full reciprocal-tail Fourier profile. -/

noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped ContDiff ComplexConjugate Interval InnerProductSpace ENNReal Topology FourierTransform

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private schwartz_logFrequency wave wave_continuous wave_norm wave_integrable
  transform1_integrable_eq from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
open private profileKernel profileResolvent profileCayley frequencyCayley frequencyCayley_inner
  scaledFrequencyDilation_cayley_ae wave_dilation from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private transform_lineData LineData.smooth LineData.derivInt LineData.decayPos LineData.decayNeg
  fourier_deriv_improper from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem profileKernel_integrable_of_rate {a : ℝ} (ha : -1 - 1/a < 0) {g : ℝ → ℝ}
    (hc : Continuous g) (hg : Integrable g) :
    Integrable (Function.uncurry (profileKernel a g)) (positiveTime.prod volume) := by
  have hcont : Continuous (Function.uncurry (profileKernel a g)) :=
    (Real.continuous_exp.comp continuous_fst.neg).mul
      (hc.comp ((Real.continuous_exp.comp (continuous_fst.div_const a)).mul continuous_snd))
  refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun t => (hg.comp_mul_left' (Real.exp_ne_zero (t/a))).const_mul (Real.exp (-t))
  · have he (t : ℝ) : -t - t/a = (-1 - 1/a)*t := by ring
    have hi : Integrable (fun t : ℝ => Real.exp (-t - t/a)) positiveTime := by
      simp_rw [show (fun t : ℝ => Real.exp (-t - t/a)) = _ from funext (fun t => congrArg Real.exp (he t))]
      exact integrableOn_exp_mul_Ioi ha 0
    apply (hi.mul_const (∫ r, ‖g r‖)).congr
    exact ae_of_all _ fun t => by
      change Real.exp (-t - t/a) * (∫ r, ‖g r‖) = ∫ r, ‖profileKernel a g t r‖
      simp only [profileKernel, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun r => |g r|), ← Real.exp_neg,
        abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rfl

private theorem transform1_resolvent_of_rate {a : ℝ} (ha : -1 - 1/a < 0) {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (ξ : ℝ) : transform1 (profileResolvent a g) ξ =
      ∫ t, (Real.exp (-t - t/a) : ℂ) * transform1 g (Real.exp (-(t/a)) * ξ) ∂positiveTime := by
  let F : ℝ × ℝ → ℂ := fun p => wave ξ p.2 * (profileKernel a g p.1 p.2 : ℂ)
  have hF : Integrable F (positiveTime.prod volume) := by
    have hwave : Continuous (fun p : ℝ × ℝ => wave ξ p.2) :=
      (wave_continuous ξ).comp continuous_snd
    have hk := (profileKernel_integrable_of_rate ha hc hg)
    exact hk.norm.mono' (hwave.aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hk).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        change ‖F p‖ ≤ ‖profileKernel a g p.1 p.2‖
        simp only [F, norm_mul, wave_norm, one_mul, Complex.norm_real, le_rfl])
  have hR : Integrable (profileResolvent a g) :=
    (profileKernel_integrable_of_rate ha hc hg).integral_prod_right
  rw [transform1_integrable_eq hR]
  have hraw : (∫ r, wave ξ r * (profileResolvent a g r : ℂ)) =
      ∫ r, (∫ t, F (t,r) ∂positiveTime) := by
    apply integral_congr_ae
    filter_upwards [(profileKernel_integrable_of_rate ha hc hg).prod_left_ae] with r hr
    have he := Complex.ofRealCLM.integral_comp_comm hr
    change (∫ t, (profileKernel a g t r : ℂ) ∂positiveTime) = (profileResolvent a g r : ℂ) at he
    rw [← he, ← integral_const_mul]
  rw [hraw, ← integral_integral_swap hF, ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (∫ r, wave ξ r * (profileKernel a g t r : ℂ)) / _ =
      (Real.exp (-t - t/a) : ℂ) * transform1 g (Real.exp (-(t/a)) * ξ)
    rw [wave_dilation, transform1_integrable_eq hg, mul_div_assoc]


private theorem exp_neg_integrable :
    Integrable (fun t : ℝ => Real.exp (-t)) positiveTime :=
  integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr (ae_of_all _ fun _ => by simp)

private theorem forward_resolvent_eq {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ r, ‖f r‖ ≤ M) {r : ℝ} (hr : r ≠ 0) :
    profileResolvent (-1) f r = (∫ x in (0 : ℝ)..r, f x)/r := by
  let K (t : ℝ) := Real.exp (-t) * f (Real.exp (-t)*r)
  let J (t : ℝ) := f (t*r)
  have hK : Continuous K := by unfold K; fun_prop
  have hJ : Continuous J := by unfold J; fun_prop
  have hKi : Integrable K positiveTime :=
    (exp_neg_integrable.mul_const M).mono' hK.aestronglyMeasurable
      (ae_of_all _ fun t => by
        dsimp only [K]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le)
  have hInt R : (∫ t in (0 : ℝ)..R, K t) = ∫ t in Real.exp (-R)..1, J t := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := fun t => Real.exp (-t)) (f' := fun t => -Real.exp (-t)) (g := J)
      (a := 0) (b := R)
      (fun t _ => by
        simpa only [Pi.neg_apply, mul_neg, mul_one] using ((hasDerivAt_id' t).neg.exp))
      (by fun_prop) hJ
    simp only [neg_zero, Real.exp_zero] at h
    rw [intervalIntegral.integral_symm (a := 1) (b := Real.exp (-R)), ← h,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [K, J, Function.comp_apply]
    ring
  have hR := intervalIntegral_tendsto_integral_Ioi 0 hKi tendsto_id
  have hPrim : Continuous (fun s => ∫ t in s..1, J t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (intervalIntegral.integral_hasDerivAt_left (hJ.intervalIntegrable t 1)
      hJ.stronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt).continuousAt
  have hL := hPrim.continuousAt (x := 0) |>.tendsto.comp
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have h := tendsto_nhds_unique_of_eventuallyEq hR hL (Eventually.of_forall hInt)
  have hEq : profileResolvent (-1) f r = ∫ t in (0 : ℝ)..1, J t := by
    simpa [profileResolvent, profileKernel, K, div_neg, div_one] using h
  rw [hEq]
  simpa [J, div_eq_mul_inv, mul_comm] using
    (intervalIntegral.integral_comp_mul_right (f := f) (a := 0) (b := 1) hr)

private theorem tensor_eq_forward {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ r, ‖f r‖ ≤ M) (hf₀ : f 0 = 0) :
    tensorT f = profileCayley (-1) f := by
  funext r
  by_cases hr : r = 0
  · subst r
    simp [tensorT, profileCayley, profileResolvent, profileKernel, hf₀]
  · rw [tensorT, profileCayley, forward_resolvent_eq hf hM hr]
    ring

private theorem forward_resolvent_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {M N : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hN : ∀ r, ‖deriv f r‖ ≤ N) (r : ℝ) :
    HasDerivAt (profileResolvent (-1) f) ((profileResolvent (-2) (deriv f) r)/2) r := by
  let F (r t : ℝ) := Real.exp (-t)*f (Real.exp (-t)*r)
  let F' (r t : ℝ) := Real.exp (-2*t)*deriv f (Real.exp (-t)*r)
  have hfc := hf.continuous
  have hdc := hf.continuous_deriv le_rfl
  have hF (r : ℝ) : Continuous (F r) := by unfold F; fun_prop
  have hF' (r : ℝ) : Continuous (F' r) := by unfold F'; fun_prop
  have hD (r t : ℝ) : HasDerivAt (F · t) (F' r t) r := by
    have hd := ((hf.differentiable (by simp) (Real.exp (-t)*r)).hasDerivAt.comp r
      ((hasDerivAt_id' r).const_mul (Real.exp (-t)))).const_mul (Real.exp (-t))
    refine hd.congr_deriv ?_
    dsimp only [F']
    rw [show (-2 : ℝ)*t = -t + -t by ring, Real.exp_add]
    ring
  have hI : Integrable (F r) positiveTime :=
    (exp_neg_integrable.mul_const M).mono' (hF r).aestronglyMeasurable
      (ae_of_all _ fun t => by
        dsimp only [F]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le)
  have hB : Integrable (fun t : ℝ => Real.exp (-2*t)*N) positiveTime :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).mul_const N
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := univ) univ_mem
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) hI (hF' r).aestronglyMeasurable
    (ae_of_all _ fun t x _ => by
      dsimp only [F']
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hN _) (Real.exp_pos _).le)
    hB (ae_of_all _ fun t x _ => hD x t)).2
  have hFun : (fun r => ∫ t, F r t ∂positiveTime) = profileResolvent (-1) f := by
    ext x
    simp [F, profileResolvent, profileKernel, div_neg, div_one]
  rw [hFun] at h
  refine h.congr_deriv ?_
  have h2 := integral_comp_mul_left_Ioi (profileKernel (-2) (deriv f) · r) (0 : ℝ)
    (by norm_num : 0 < (2 : ℝ))
  have he (u : ℝ) : profileKernel (-2) (deriv f) (2*u) r = F' r u := by
    simp only [profileKernel, F', neg_mul]
    rw [show (2 : ℝ)*u / (-2) = -u by ring]
  simp_rw [he] at h2
  simpa only [profileResolvent, positiveTime, mul_zero, smul_eq_mul, div_eq_inv_mul] using h2

private theorem transform1_deriv_of_data {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hi : Integrable (deriv f)) (hpos : Tendsto f atTop (𝓝 0)) (hneg : Tendsto f atBot (𝓝 0))
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    transform1 (deriv f) ξ = (ξ : ℂ)*Complex.I*transform1 f ξ := by
  have he := fourier_deriv_improper hf hi hpos hneg hξ
  rw [transform1_integrable_eq hi]
  have hraw : (𝓕 (fun x : ℝ => Complex.ofReal (deriv f x))) (ξ/(2*Real.pi)) =
      ∫ x, wave ξ x * Complex.ofReal (deriv f x) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr with x
    have ha : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -ξ*x := by
      field_simp [Real.pi_ne_zero]
    change Complex.exp (Complex.ofReal (-2 * Real.pi * x * (ξ / (2 * Real.pi))) * Complex.I) *
      Complex.ofReal (deriv f x) = _
    rw [ha, wave, cis, mul_comm Complex.I]
  rw [hraw] at he
  rw [he]
  have hs : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2*Real.pi)).ne'
  field_simp [hs]

private theorem transform1_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    transform1 (fun r => f r - g r) ξ = transform1 f ξ - transform1 g ξ := by
  change transform1 (f-g) ξ = _
  rw [transform1_integrable_eq (hf.sub hg), transform1_integrable_eq hf, transform1_integrable_eq hg]
  simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [integral_sub (wave_integrable hf ξ) (wave_integrable hg ξ), sub_div]

/-- Fourier realizes the forward Cayley operation at each positive frequency,
with the literal whole-ray tensor primitive. -/
theorem transform1_tensorT (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hZero : ∀ r ≤ a, f r = 0) (hTail : ∀ r ≥ b, f r = 0)
    {ξ : ℝ} (hξ : 0 < ξ) :
    transform1 (tensorT f) ξ = frequencyCayley (-1) (transform1 f) ξ := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hf.continuous
  have hds : HasCompactSupport (deriv f) := hs.deriv
  have hdc := hf.continuous_deriv (by simp)
  obtain ⟨N, hN⟩ := hds.exists_bound_of_continuous hdc
  obtain ⟨⟨hf₁, _, _, hdI, hdP, hdN⟩, ⟨ht₁, _, _, htI, htP, htN⟩⟩ :=
    transform_lineData ha hab (hf.of_le (by simp)) hZero hTail
  have hF := tensor_eq_forward hf.continuous hM (hZero 0 ha.le)
  have hDeriv : deriv (tensorT f) = fun t => deriv f t - profileResolvent (-2) (deriv f) t := by
    funext t
    rw [hF]
    unfold profileCayley
    have hd' := (hf₁.differentiable (by simp) t).hasDerivAt
    exact (hd'.sub ((forward_resolvent_deriv hf₁ hM hN t).const_mul 2)).deriv.trans (by ring)
  have ha' : -1 - 1/(-2 : ℝ) < 0 := by norm_num
  have hInt : Integrable (profileResolvent (-2) (deriv f)) :=
    (profileKernel_integrable_of_rate ha' hdc hdI).integral_prod_right
  have hFt := transform1_deriv_of_data ht₁ htI htP htN hξ.ne'
  rw [hDeriv, transform1_sub hdI hInt, transform1_resolvent_of_rate ha' hdc hdI ξ,
    transform1_deriv_of_data hf₁ hdI hdP hdN hξ.ne'] at hFt
  have hIntegral :
      (∫ t, (Real.exp (-t - t/(-2)) : ℂ) *
        transform1 (deriv f) (Real.exp (-(t/(-2))) * ξ) ∂positiveTime) =
        ((ξ : ℂ)*Complex.I)* (2*∫ t, transform1 f (Real.exp t*ξ) ∂positiveTime) := by
    have hC := integral_comp_mul_left_Ioi (fun t => transform1 f (Real.exp (t/2)*ξ))
      (0 : ℝ) (by norm_num : 0 < (2 : ℝ))
    have he (t : ℝ) : (2 : ℝ)*t/2 = t := by ring
    simp only [he, mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] at hC
    have hL :
        (∫ t, transform1 f (Real.exp (t/2)*ξ) ∂positiveTime) =
          2*∫ t, transform1 f (Real.exp t*ξ) ∂positiveTime := by
      change (∫ t in Ioi (0 : ℝ), transform1 f (Real.exp (t/2)*ξ)) = _
      rw [hC, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0), one_mul]
    rw [← hL, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => by
      dsimp only
      rw [show -t - t/(-2 : ℝ) = -(t/2) by ring, show -(t/(-2 : ℝ)) = t/2 by ring,
        transform1_deriv_of_data hf₁ hdI hdP hdN
          (mul_ne_zero (Real.exp_ne_zero _) hξ.ne'), ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hIntegral, ← mul_sub] at hFt
  have hm : (ξ : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hξ.ne') Complex.I_ne_zero
  rw [← mul_left_cancel₀ hm hFt]
  unfold frequencyCayley
  simp [div_neg, div_one]

/-- The uncut reciprocal tensor tails preserve the complex positive-ray Gram. -/
theorem tensorT_radialGram {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfS : HasCompactSupport f) (hgS : HasCompactSupport g) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfA : ∀ r ≤ a, f r = 0) (hgA : ∀ r ≤ a, g r = 0)
    (hfB : ∀ r ≥ b, f r = 0) (hgB : ∀ r ≥ b, g r = 0) :
    radialGram (tensorT f) (tensorT g) = radialGram f g := by
  let F := transform1 f
  let G := transform1 g
  have hF := gramData_of_smooth_compact hf hfS
  have hG := gramData_of_smooth_compact hg hgS
  obtain ⟨M, hM⟩ := hF.logBound
  obtain ⟨N, hN⟩ := hG.logBound
  unfold radialGram
  calc
    _ = ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
        (conj (frequencyCayley (-1) F ξ) * frequencyCayley (-1) G ξ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ξ hξ
      dsimp only
      rw [transform1_tensorT f hf hfS ha hab hfA hfB hξ,
        transform1_tensorT g hg hgS ha hab hgA hgB hξ]
    _ = _ := frequencyCayley_inner (-1) hF.logContinuous hG.logContinuous hF.logMem hG.logMem M N hM hN

end QG.Scalar.Measurements.Area.Cone
