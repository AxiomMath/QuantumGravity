import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

/-! The complex positive-frequency Gram of the degree-two scalar profile. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Interval InnerProductSpace ENNReal Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private positiveTime decay decay_continuous decay_integrable logShift_toLp_ae
  logFrequencyProfile_dipole logResolvent
  StrongUnitaryGroup.resolvent_integrable from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private schwartz_logFrequency wave wave_continuous wave_norm wave_integrable
  transform1_integrable_eq lineDilationResolvent lineDilationKernel from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

private def scaledFrequencyDilation (a : ℝ) : StrongUnitaryGroup LogFrequencyL2 where
  action t := positiveFrequencyDilation.action (t/a)
  zero x := by simpa only [zero_div] using positiveFrequencyDilation.zero x
  add s t x := by
    rw [add_div]
    exact positiveFrequencyDilation.add (s/a) (t/a) x
  continuous_orbit x := (positiveFrequencyDilation.continuous_orbit x).comp
    (continuous_id.div_const a)

private def scaledLogResolvent (a : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t, decay t * f (u - t/a) ∂positiveTime

private theorem scaledLogResolvent_ae (a : ℝ) {f : ℝ → ℂ} (hc : Continuous f) (hf : MemLp f 2 volume)
    (M : ℝ) (hb : ∀ u, ‖f u‖ ≤ M) :
    (scaledFrequencyDilation a).resolvent (hf.toLp f) =ᵐ[volume] scaledLogResolvent a f := by
  let F : ℝ × ℝ → ℂ := fun p => decay p.1 * f (p.2 - p.1/a)
  have hF : Continuous F := (decay_continuous.comp continuous_fst).mul
    (hc.comp (continuous_snd.sub (continuous_fst.div_const a)))
  have hF_bound (t u : ℝ) : ‖F (t,u)‖ ≤ ‖decay t‖ * M := by
    rw [show F (t,u) = decay t * f (u-t/a) from rfl, norm_mul]
    gcongr
    exact hb _
  have hdom := decay_integrable.norm.mul_const M
  have hF_int (s : Set ℝ) (hμs : volume s < (∞ : ℝ≥0∞)) :
      Integrable F (positiveTime.prod (volume.restrict s)) := by
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict s) :=
      integrableOn_const hμs.ne
    refine (hdom.mul_prod hconst).mono' hF.aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by simpa using hF_bound p.1 p.2
  let A := (scaledFrequencyDilation a).resolvent (hf.toLp f)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμs
    let _ : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hμs⟩
    exact ((Lp.memLp A).restrict s).integrable (by norm_num)
  · intro s hs hμs
    exact (hF_int s hμs).integral_prod_right
  · intro s hs hμs
    let z : LogFrequencyL2 := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    have htest (v : LogFrequencyL2) : ⟪z, v⟫_ℂ = ∫ u in s, v u := by
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      simp only [RCLike.inner_apply, map_one, mul_one]
    rw [← htest A]
    change ⟪z, (scaledFrequencyDilation a).resolvent (hf.toLp f)⟫_ℂ = _
    change ⟪z, ∫ t, decay t • (scaledFrequencyDilation a).action t (hf.toLp f)
      ∂positiveTime⟫_ℂ = _
    rw [← integral_inner (StrongUnitaryGroup.resolvent_integrable (scaledFrequencyDilation a) (hf.toLp f))]
    calc
      _ = ∫ t, (∫ u, F (t,u) ∂(volume.restrict s)) ∂positiveTime := by
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          change ⟪z, decay t • (scaledFrequencyDilation a).action t (hf.toLp f)⟫_ℂ = _
          rw [htest]
          apply setIntegral_congr_ae hs
          filter_upwards [Lp.coeFn_smul (decay t)
            ((scaledFrequencyDilation a).action t (hf.toLp f)), logShift_toLp_ae hf (t/a)]
            with u h₁ h₂ _
          rw [h₁, Pi.smul_apply]
          change decay t • (positiveFrequencyDilation.action (t/a) (hf.toLp f)) u = F (t,u)
          rw [h₂, smul_eq_mul]
      _ = _ := by
        change _ = ∫ u, (∫ t, F (t,u) ∂positiveTime) ∂(volume.restrict s)
        exact integral_integral_swap (hF_int s hμs)

/-- The pointwise positive-frequency image of the dilation Cayley transform. -/
private def frequencyCayley (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  f ξ - 2 * ∫ t in Ioi (0 : ℝ), (Real.exp (-t - t/a) : ℂ) * f (Real.exp (-(t/a)) * ξ)

private theorem logFrequencyProfile_cayley (a : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    logFrequencyProfile (frequencyCayley a f) u =
      logFrequencyProfile f u - 2 * scaledLogResolvent a (logFrequencyProfile f) u := by
  unfold logFrequencyProfile frequencyCayley scaledLogResolvent
  rw [mul_sub, ← mul_assoc, mul_comm (Real.exp u : ℂ) 2, mul_assoc, ← integral_const_mul]
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (Real.exp u : ℂ) * ((Real.exp (-t - t/a) : ℂ) * f (Real.exp (-(t/a)) * Real.exp u)) =
      (Real.exp (-t) : ℂ) * ((Real.exp (u-t/a) : ℂ) * f (Real.exp (u-t/a)))
    have hu : Real.exp (u-t/a) = Real.exp u * Real.exp (-(t/a)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have ht : Real.exp (-t - t/a) = Real.exp (-t) * Real.exp (-(t/a)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hu, ht, mul_comm (Real.exp (-(t/a))) (Real.exp u), Complex.ofReal_mul, Complex.ofReal_mul]
    ring

/-- The pointwise frequency formula realizes the Hilbert Cayley transform. -/
private theorem scaledFrequencyDilation_cayley_ae (a : ℝ) {f : ℝ → ℂ}
    (hc : Continuous (logFrequencyProfile f)) (hf : MemLp (logFrequencyProfile f) 2 volume)
    (M : ℝ) (hb : ∀ u, ‖logFrequencyProfile f u‖ ≤ M) :
    (scaledFrequencyDilation a).cayley (hf.toLp _) =ᵐ[volume]
      logFrequencyProfile (frequencyCayley a f) := by
  let x := hf.toLp (logFrequencyProfile f)
  let y := (scaledFrequencyDilation a).resolvent x
  change ⇑(x - (2 : ℂ) • y) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub x ((2 : ℂ) • y), Lp.coeFn_smul (2 : ℂ) y,
    scaledLogResolvent_ae a hc hf M hb, hf.coeFn_toLp] with u h₁ h₂ h₃ h₄
  rw [logFrequencyProfile_cayley]
  change y u = _ at h₃
  change x u = _ at h₄
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul]

/-- The dipole frequency formula preserves the full complex Gram with
weight `ξ dξ`. Each input has a continuous bounded log representative in
Lebesgue `L²`; the output has finite weighted norm by the Cayley identity. -/
private theorem frequencyCayley_inner (a : ℝ) {f g : ℝ → ℂ}
    (hcf : Continuous (logFrequencyProfile f)) (hcg : Continuous (logFrequencyProfile g))
    (hf : MemLp (logFrequencyProfile f) 2 volume)
    (hg : MemLp (logFrequencyProfile g) 2 volume)
    (Mf Mg : ℝ) (hbf : ∀ u, ‖logFrequencyProfile f u‖ ≤ Mf)
    (hbg : ∀ u, ‖logFrequencyProfile g u‖ ≤ Mg) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      (conj (frequencyCayley a f ξ) * frequencyCayley a g ξ)) =
    ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (f ξ) * g ξ) := by
  let xf := (scaledFrequencyDilation a).cayley (hf.toLp _)
  let xg := (scaledFrequencyDilation a).cayley (hg.toLp _)
  have ef := scaledFrequencyDilation_cayley_ae a hcf hf Mf hbf
  have eg := scaledFrequencyDilation_cayley_ae a hcg hg Mg hbg
  have hF := (Lp.memLp xf).ae_eq ef
  have hG := (Lp.memLp xg).ae_eq eg
  rw [← logFrequencyProfile_inner hF hG, ← logFrequencyProfile_inner hf hg]
  rw [show hF.toLp _ = xf from Lp.ext (hF.coeFn_toLp.trans ef.symm),
    show hG.toLp _ = xg from Lp.ext (hG.coeFn_toLp.trans eg.symm)]
  exact (scaledFrequencyDilation a).cayley_inner _ _


private def profileKernel (a : ℝ) (g : ℝ → ℝ) (t r : ℝ) : ℝ :=
  Real.exp (-t) * g (Real.exp (t/a) * r)

private def profileResolvent (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t, profileKernel a g t r ∂positiveTime

/-- The real dipole operation on the full zero-extended line. -/
private def profileCayley (a : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r - 2 * profileResolvent a g r

private theorem profileKernel_integrable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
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
      exact integrableOn_exp_mul_Ioi (by linarith [one_div_pos.mpr ha]) 0
    apply (hi.mul_const (∫ r, ‖g r‖)).congr
    exact ae_of_all _ fun t => by
      change Real.exp (-t - t/a) * (∫ r, ‖g r‖) = ∫ r, ‖profileKernel a g t r‖
      simp only [profileKernel, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun r => |g r|), ← Real.exp_neg,
        abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rfl

private theorem profileResolvent_integrable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hc : Continuous g) (hg : Integrable g) : Integrable (profileResolvent a g) :=
  (profileKernel_integrable ha hc hg).integral_prod_right

private theorem profileCayley_integrable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hc : Continuous g)
    (hg : Integrable g) : Integrable (profileCayley a g) :=
  hg.sub ((profileResolvent_integrable ha hc hg).const_mul 2)

private theorem wave_dilation (a : ℝ) (g : ℝ → ℝ) (t ξ : ℝ) :
    (∫ r, wave ξ r * (profileKernel a g t r : ℂ)) =
      (Real.exp (-t - t/a) : ℂ) * ∫ r, wave (Real.exp (-(t/a)) * ξ) r * (g r : ℂ) := by
  let K : ℝ → ℂ := fun r => wave (Real.exp (-(t/a)) * ξ) r * (g r : ℂ)
  have he (r : ℝ) : wave ξ r = wave (Real.exp (-(t/a)) * ξ) (Real.exp (t/a) * r) := by
    unfold wave
    congr 1
    rw [show -(Real.exp (-(t/a)) * ξ) * (Real.exp (t/a) * r) =
      -(Real.exp (-(t/a)) * Real.exp (t/a)) * ξ * r by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  calc
    _ = (Real.exp (-t) : ℂ) * ∫ r, K (Real.exp (t/a) * r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change wave ξ r * (profileKernel a g t r : ℂ) = _
        rw [he, profileKernel, Complex.ofReal_mul]
        dsimp [K]
        ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, ← Real.exp_neg, abs_of_pos (Real.exp_pos _),
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show -t + -(t/a) = -t - t/a by ring]

private theorem transform1_resolvent {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (ξ : ℝ) : transform1 (profileResolvent a g) ξ =
      ∫ t, (Real.exp (-t - t/a) : ℂ) * transform1 g (Real.exp (-(t/a)) * ξ) ∂positiveTime := by
  let F : ℝ × ℝ → ℂ := fun p => wave ξ p.2 * (profileKernel a g p.1 p.2 : ℂ)
  have hF : Integrable F (positiveTime.prod volume) := by
    have hwave : Continuous (fun p : ℝ × ℝ => wave ξ p.2) :=
      (wave_continuous ξ).comp continuous_snd
    have hk := (profileKernel_integrable ha hc hg)
    exact hk.norm.mono' (hwave.aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hk).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        change ‖F p‖ ≤ ‖profileKernel a g p.1 p.2‖
        simp only [F, norm_mul, wave_norm, one_mul, Complex.norm_real, le_rfl])
  rw [transform1_integrable_eq (profileResolvent_integrable ha hc hg)]
  have hraw : (∫ r, wave ξ r * (profileResolvent a g r : ℂ)) =
      ∫ r, (∫ t, F (t,r) ∂positiveTime) := by
    apply integral_congr_ae
    filter_upwards [(profileKernel_integrable ha hc hg).prod_left_ae] with r hr
    have he := Complex.ofRealCLM.integral_comp_comm hr
    change (∫ t, (profileKernel a g t r : ℂ) ∂positiveTime) = (profileResolvent a g r : ℂ) at he
    rw [← he, ← integral_const_mul]
  rw [hraw, ← integral_integral_swap hF, ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change (∫ r, wave ξ r * (profileKernel a g t r : ℂ)) / _ =
      (Real.exp (-t - t/a) : ℂ) * transform1 g (Real.exp (-(t/a)) * ξ)
    rw [wave_dilation, transform1_integrable_eq hg, mul_div_assoc]

/-- Exact compatibility of the dipole operation with the canonical Fourier transform. -/
private theorem transform1_profileCayley {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (ξ : ℝ) : transform1 (profileCayley a g) ξ = frequencyCayley a (transform1 g) ξ := by
  have hi := profileResolvent_integrable ha hc hg
  rw [transform1_integrable_eq (profileCayley_integrable ha hc hg), frequencyCayley,
    ← transform1_resolvent ha hc hg, transform1_integrable_eq hg, transform1_integrable_eq hi]
  have he (r : ℝ) : wave ξ r * (profileCayley a g r : ℂ) =
      wave ξ r * (g r : ℂ) - 2 * (wave ξ r * (profileResolvent a g r : ℂ)) := by
    unfold profileCayley
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (wave_integrable hg ξ) ((wave_integrable hi ξ).const_mul 2),
    integral_const_mul, sub_div, mul_div_assoc]

private theorem profileCayley_two_ray (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    profileCayley 2 g r = g r - 4*r^2*(∫ t in Ioi r, g t/t^3) := by
  let K (u : ℝ) := Real.exp (-2*u) * g (Real.exp u * r)
  let P (t : ℝ) := g t/t^3
  have hs : profileResolvent 2 g r = 2 * ∫ u in Ioi (0 : ℝ), K u := by
    have h := integral_comp_mul_left_Ioi (profileKernel 2 g · r) (0 : ℝ) (by norm_num : 0 < (2 : ℝ))
    have he (u : ℝ) : profileKernel 2 g (2*u) r = K u := by simp [profileKernel, K]
    simp_rw [he] at h
    have h' : (∫ u in Ioi (0 : ℝ), K u) = (2 : ℝ)⁻¹ * profileResolvent 2 g r := by
      simpa only [profileResolvent, mul_zero, smul_eq_mul] using h
    linarith
  have hK : (∫ u in Ioi (0 : ℝ), K u) = r^2 * ∫ t in Ioi r, P t := by
    have h : (∫ u in Ioi (0 : ℝ), K u) = ∫ x in Ioi (1 : ℝ), r^3 * P (r*x) := by
      rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only [K, P, smul_eq_mul]
      have he : Real.exp (-2*t) = ((Real.exp t)^2)⁻¹ := by
        rw [show -2*t = -(t+t) by ring, Real.exp_neg, Real.exp_add, pow_two]
      rw [he, mul_comm (Real.exp t) r]
      field_simp [hr.ne', Real.exp_ne_zero t]
    rw [h, integral_const_mul, integral_comp_mul_left_Ioi P 1 hr, mul_one, smul_eq_mul]
    field_simp [hr.ne']
  rw [profileCayley, hs, hK]
  ring

private theorem profileCayley_two_rim {g : ℝ → ℝ} {r T : ℝ} (hr : 0 < r) (hRT : r ≤ T)
    (hT : ∀ x > T, g x = 0) :
    profileCayley 2 g r = g r - 4*r^2*(∫ t in r..T, g t/t^3) := by
  rw [profileCayley_two_ray g hr, intervalIntegral.integral_of_le hRT]
  have h : (∫ x in Ioi r, g x / x^3) = ∫ x in Ioc r T, g x / x^3 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    have hxT : T < x := lt_of_not_ge fun hle => hx.2 ⟨hx.1, hle⟩
    rw [hT x hxT, zero_div]
  rw [h]

private theorem profileCayley_of_nonpos (a : ℝ) {g : ℝ → ℝ} (h : ∀ r ≤ 0, g r = 0) {r : ℝ}
    (hr : r ≤ 0) : profileCayley a g r = 0 := by
  unfold profileCayley profileResolvent profileKernel
  simp only [h r hr, h _ (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hr),
    mul_zero, integral_zero, sub_zero]

private theorem band_profile_zero {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range)
    {r : ℝ} (hr : r ∉ I.range) : g r = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))

private theorem dipoleLine_above_rim {g : ℝ → ℝ} {r T : ℝ} (hr : 0 < r) (hRT : T < r)
    (hT : ∀ x > T, g x = 0) : dipoleLine g r = 0 := by
  rw [dipoleLine_eq_ray g hr, hT r hRT]
  have h : (∫ x in Ioi r, g x / x^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (show g x / x^2 = 0 by rw [hT x (hRT.trans hx), zero_div])
  rw [h, mul_zero, sub_zero]

open private quadrupole_profile_div_continuous from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

private theorem quadrupole_compose_on_band (I : Band) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : 0 < r) (hrT : r ≤ 2*I.center) :
    profileCayley 2 (dipoleLine g) r = scalarQuadrupoleRadialProfile (2*I.center) g r := by
  let T := 2*I.center
  let a (t : ℝ) := ∫ x in t..T, g x / x^2
  let p (t : ℝ) := g t / t^3
  have hB : I.B < T := by unfold T Band.B; linarith [I.inside.2]
  have hT : 0 < T := hr.trans_le hrT
  have hgT : ∀ x > T, g x = 0 :=
    fun x hx => band_profile_zero hs (fun h => (hB.trans hx).not_gt h.2)
  have hdT : ∀ x > T, dipoleLine g x = 0 :=
    fun x hx => dipoleLine_above_rim (hT.trans hx) hx hgT
  have ha₀ : Continuous (fun t => g t / t^2) := quadrupole_profile_div_continuous hg hs 2
  have ha₁ (t : ℝ) : HasDerivAt a (-(g t / t^2)) t :=
    intervalIntegral.integral_hasDerivAt_left (ha₀.intervalIntegrable t T)
      ha₀.stronglyMeasurable.stronglyMeasurableAtFilter ha₀.continuousAt
  have ha : Continuous a := continuous_iff_continuousAt.mpr fun t => (ha₁ t).continuousAt
  have hp : Continuous p := quadrupole_profile_div_continuous hg hs 3
  have haT : a T = 0 := intervalIntegral.integral_same
  have hpow : ContinuousOn (fun t : ℝ => t^2) (Icc r T) := (continuous_id.pow 2).continuousOn
  have hq : ∀ t ∈ Icc r T, (t : ℝ) ≠ 0 := fun t ht => (hr.trans_le ht.1).ne'
  have hq₂ : ContinuousOn (fun t : ℝ => a t / t^2) (Icc r T) :=
    ha.continuousOn.div hpow (fun t ht => pow_ne_zero _ (hq t ht))
  have hi₁ := hp.intervalIntegrable r T (μ := volume)
  have hi₂ : IntervalIntegrable (fun t => a t/t^2) volume r T :=
    hq₂.intervalIntegrable_of_Icc hrT (μ := volume)
  have hc : ContinuousOn (fun t : ℝ => a t / t) (Icc r T) :=
    ha.continuousOn.div continuous_id.continuousOn hq
  have hF (t : ℝ) (ht : t ∈ Ioo r T) :
      HasDerivAt (fun x => a x / x) (-p t - a t/t^2) t := by
    have ht₀ := (hr.trans ht.1).ne'
    refine ((ha₁ t).div (hasDerivAt_id' t) ht₀).congr_deriv ?_
    dsimp only [p]
    field_simp [ht₀]
  have ih : (∫ t in r..T, a t/t^2) = a r/r - ∫ t in r..T, p t := by
    have hi₁' : IntervalIntegrable (fun t => -p t) volume r T := hi₁.neg
    have he : (∫ t in r..T, -p t - a t/t^2) = a T/T - a r/r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrT hc hF (hi₁'.sub hi₂)
    rw [intervalIntegral.integral_sub hi₁' hi₂, intervalIntegral.integral_neg, haT,
      zero_div, zero_sub] at he
    linarith
  have hc₁ : (∫ t in r..T, dipoleLine g t/t^3) =
      (∫ t in r..T, p t) - 2*(∫ t in r..T, a t/t^2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi₁ (hi₂.const_mul 2)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hrT] at ht
    dsimp only [p]
    rw [dipoleLine_eq_rim (hr.trans_le ht.1) ht.2 hgT]
    change (g t - 2*t*a t)/t^3 = g t/t^3 - 2*(a t/t^2)
    field_simp [hq t ht]
  change _ = scalarQuadrupoleRadialProfile T g r
  rw [profileCayley_two_rim hr hrT hdT, hc₁, ih, dipoleLine_eq_rim hr hrT hgT]
  change g r - 2*r*a r - 4*r^2*((∫ t in r..T, p t) - 2*(a r/r - ∫ t in r..T, p t)) =
    g r + 6*r*a r - 12*r^2*(∫ t in r..T, p t)
  field_simp [hr.ne']
  ring

/-- The fixed-mark degree-two profile extended by zero outside the positive
ray and past the original rim. -/
def scalarQuadrupoleLine (I : Band) (g : ℝ → ℝ) : ℝ → ℝ :=
  (Ioc 0 (2*I.center)).indicator (scalarQuadrupoleRadialProfile (2*I.center) g)

private theorem scalarQuadrupoleLine_eq (I : Band) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) : scalarQuadrupoleLine I g = profileCayley 2 (dipoleLine g) := by
  let T := 2*I.center
  have hB : I.B < T := by unfold T Band.B; linarith [I.inside.2]
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hT : 0 < T := by unfold T; linarith [I.inside.1, I.inside.2]
  have hgT : ∀ x > T, g x = 0 :=
    fun x hx => band_profile_zero hs (fun h => (hB.trans hx).not_gt h.2)
  have hg0 : ∀ x ≤ 0, g x = 0 :=
    fun x hx => band_profile_zero hs (fun h => (hA.trans h.1).not_ge hx)
  have hdT : ∀ x > T, dipoleLine g x = 0 :=
    fun x hx => dipoleLine_above_rim (hT.trans hx) hx hgT
  funext r
  change (Ioc 0 T).indicator _ r = _
  by_cases hr : 0 < r
  · by_cases hrT : r ≤ T
    · rw [indicator_of_mem (show r ∈ Ioc 0 T from ⟨hr, hrT⟩), quadrupole_compose_on_band I hg hs hr hrT]
    · rw [indicator_of_notMem (fun h : r ∈ Ioc 0 T => hrT h.2),
        profileCayley_two_ray (dipoleLine g) hr, hdT r (lt_of_not_ge hrT)]
      have h : (∫ x in Ioi r, dipoleLine g x / x^3) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (show dipoleLine g x / x^3 = 0 by rw [hdT x ((lt_of_not_ge hrT).trans hx), zero_div])
      rw [h, mul_zero, sub_zero]
  · rw [indicator_of_notMem (fun h : r ∈ Ioc 0 T => hr h.1),
      profileCayley_of_nonpos 2 (fun x hx => dipoleLine_of_nonpos hg0 hx) (le_of_not_gt hr)]

private theorem profileCayley_continuous (a : ℝ) {g : ℝ → ℝ} (hc : Continuous g)
    (M : ℝ) (hb : ∀ x, ‖g x‖ ≤ M) : Continuous (profileCayley a g) := by
  have hdec : Integrable (fun t : ℝ => Real.exp (-t)) positiveTime :=
    integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr
      (ae_of_all _ fun t => by simp)
  have hk : Continuous (profileResolvent a g) := by
    unfold profileResolvent
    apply continuous_of_dominated (bound := fun t => Real.exp (-t)*M)
    · intro r
      apply Continuous.aestronglyMeasurable
      unfold profileKernel
      fun_prop
    · intro r
      exact ae_of_all _ fun t => by
        rw [profileKernel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
    · exact hdec.mul_const M
    · exact ae_of_all _ fun t => by
        unfold profileKernel
        fun_prop
  exact hc.sub (hk.const_mul 2)

private theorem dipoleLine_continuous {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    Continuous (dipoleLine g) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  have h : profileCayley 1 g = dipoleLine g := by
    ext r
    unfold profileCayley profileResolvent profileKernel dipoleLine
    simp only [lineDilationResolvent, lineDilationKernel, div_one]
  rw [← h]
  exact profileCayley_continuous 1 hc M hM

private theorem dipole_log_bound {f : ℝ → ℂ} (M : ℝ) (hb : ∀ u, ‖logFrequencyProfile f u‖ ≤ M)
    (u : ℝ) : ‖logFrequencyProfile (positiveFrequencyDipole f) u‖ ≤ 3*M := by
  rw [logFrequencyProfile_dipole]
  have hD : (∫ t, ‖decay t‖ ∂positiveTime) = 1 := by
    simpa only [decay, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using
      integral_exp_neg_Ioi_zero
  have hL : ‖logResolvent (logFrequencyProfile f) u‖ ≤ M := by
    unfold logResolvent
    have h := norm_integral_le_of_norm_le
      (f := fun t => decay t * logFrequencyProfile f (u-t)) (decay_integrable.norm.mul_const M)
      (ae_of_all _ fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    rwa [integral_mul_const, hD, one_mul] at h
  calc
    _ ≤ ‖logFrequencyProfile f u‖ + ‖2 * logResolvent (logFrequencyProfile f) u‖ :=
      norm_sub_le _ _
    _ ≤ 3*M := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [hb u]

open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction

private theorem dipole_log_inputs (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    Continuous (dipoleLine g) ∧ Integrable (dipoleLine g) ∧
      Continuous (logFrequencyProfile (transform1 (dipoleLine g))) ∧
      MemLp (logFrequencyProfile (transform1 (dipoleLine g))) 2 volume ∧
      ∃ M : ℝ, ∀ u, ‖logFrequencyProfile (transform1 (dipoleLine g)) u‖ ≤ M := by
  have hsg : HasCompactSupport g :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g) (hs.trans Ioo_subset_Icc_self)
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hsg
  have hd := dipoleLine_integrable hg.continuous hi
  obtain ⟨G, hG⟩ := transform1_schwartz hg hsg
  obtain ⟨hc, hm, M, hb⟩ := schwartz_logFrequency G
  rw [hG] at hc hm hb
  have he := positiveFrequencyDilation_cayley_ae hc hm M hb
  have hFour : transform1 (dipoleLine g) = positiveFrequencyDipole (transform1 g) :=
    funext (transform1_dipoleLine hg.continuous hi)
  refine ⟨dipoleLine_continuous hg.continuous hsg, hd, ?_, ?_, 3*M, ?_⟩
  · exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul
      ((transform1_of_integrable_continuous hd).comp Real.continuous_exp)
  · rw [hFour]
    exact (Lp.memLp _).ae_eq he
  · rw [hFour]
    exact dipole_log_bound M hb

/-- The exact complex Gram for the full degree-two transform at positive
frequencies with weight ξ dξ. Both original profiles are smooth and supported
in the same open band, with arbitrary tip moments. -/
theorem scalarQuadrupoleLine_complex_gram (I : Band) {g h : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hsg : tsupport g ⊆ I.range) (hsh : tsupport h ⊆ I.range) :
    (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
      (conj (transform1 (scalarQuadrupoleLine I g) ξ) *
        transform1 (scalarQuadrupoleLine I h) ξ)) =
      ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 g ξ) * transform1 h ξ) := by
  have h1g : HasCompactSupport g :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g) (hsg.trans Ioo_subset_Icc_self)
  have h1h : HasCompactSupport h :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport h) (hsh.trans Ioo_subset_Icc_self)
  obtain ⟨hcg, hig, hlg, hmg, Mg, hbg⟩ := dipole_log_inputs I hg hsg
  obtain ⟨hch, hih, hlh, hmh, Mh, hbh⟩ := dipole_log_inputs I hh hsh
  simp_rw [scalarQuadrupoleLine_eq I hg.continuous hsg, scalarQuadrupoleLine_eq I hh.continuous hsh,
    transform1_profileCayley (by norm_num : (0 : ℝ) < 2) hcg hig,
    transform1_profileCayley (by norm_num : (0 : ℝ) < 2) hch hih]
  rw [frequencyCayley_inner 2 hlg hlh hmg hmh Mg Mh hbg hbh]
  exact dipoleLine_complex_gram hg hh h1g h1h

/-- The degree-two frequency transform is square integrable for the physical
polar measure ξ dξ. -/
theorem scalarQuadrupoleLine_weighted_integrable (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    IntegrableOn (fun ξ : ℝ => ξ * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2) (Ioi 0) := by
  obtain ⟨hcg, hig, hlg, hmg, Mg, hbg⟩ := dipole_log_inputs I hg hs
  have he := scaledFrequencyDilation_cayley_ae 2 hlg hmg Mg hbg
  have hlog := (Lp.memLp _).ae_eq he
  apply (integrable_comp_exp (fun ξ : ℝ => ξ * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2)).1
  have hi := (memLp_two_iff_integrable_sq_norm hlog.aestronglyMeasurable).1 hlog
  apply hi.congr
  exact ae_of_all _ fun u => by
    simp only [logFrequencyProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), smul_eq_mul, pow_two, scalarQuadrupoleLine_eq I hg.continuous hs,
      transform1_profileCayley (by norm_num : (0 : ℝ) < 2) hcg hig]
    ring

theorem scalarQuadrupoleLine_integrable (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : Integrable (scalarQuadrupoleLine I g) := by
  obtain ⟨hc, hi, _, _, _, _⟩ := dipole_log_inputs I hg hs
  rw [scalarQuadrupoleLine_eq I hg.continuous hs]
  exact profileCayley_integrable (by norm_num : (0 : ℝ) < 2) hc hi

end QG.Scalar.Laboratory
