import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitKernelFourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Diagonalization of the installed interior scalar pairing. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped FourierTransform ComplexConjugate ContDiff Convolution InnerProductSpace

namespace QG.Scalar.Laboratory

open private compactDiagonal_integrable compactProduct_integrable interior_ae_offDiagonal from
  QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
open private line_fourier_ae_eq_L2 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private areaOrbit_support from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

private abbrev lineProd : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private theorem areaKernel_log_split {d : ℝ} (hd : d ≠ 0) :
    areaInteriorLogitGramKernel d = max d 0 - areaLogitKernelDecay d := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hx : Real.exp d < 1 := Real.exp_lt_one_iff.mpr hn
    rw [areaInteriorLogitGramKernel, areaLogitKernelDecay, max_eq_right hn.le, abs_of_neg hn,
      neg_neg, sub_neg_eq_add, zero_add, ← Real.log_neg_eq_log (Real.exp d - 1)]
    congr 1
    ring
  · have hx : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
    have h : Real.exp d - 1 = Real.exp d * (1 - Real.exp (-d)) := by
      rw [Real.exp_neg, mul_sub, mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne']
    rw [areaInteriorLogitGramKernel, areaLogitKernelDecay, max_eq_left hp.le, abs_of_pos hp,
      h, Real.log_mul (Real.exp_pos _).ne' (sub_pos.mpr hx).ne', Real.log_exp, sub_neg_eq_add]

private theorem areaKernel_max_inner {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) (u : ℝ) :
    (∫ v, deriv g v * max (u-v) 0) = ∫ v in Iio u, g v := by
  let F := fun v => g v * (u-v)
  have hF : ContDiff ℝ 1 F := hg.mul (contDiff_const.sub contDiff_id)
  have hFK : HasCompactSupport F := hgK.mul_right
  have hDer (v : ℝ) : deriv F v = deriv g v * (u-v) - g v := by
    have h := (hg.differentiable (by simp) v).hasDerivAt.mul ((hasDerivAt_id' v).const_sub u)
    change deriv (g * fun x => u-x) v = _
    rw [h.deriv]
    ring
  have hI : Integrable (fun v => deriv g v * (u-v)) :=
    (hg.continuous_deriv_one.mul (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      hgK.deriv.mul_right
  have hG : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgK
  have h0 := hFK.integral_Iic_deriv_eq hF u
  rw [show F u = 0 by simp [F]] at h0
  simp_rw [hDer] at h0
  rw [integral_sub hI.integrableOn hG.integrableOn, sub_eq_zero] at h0
  have he : (fun v => deriv g v * max (u-v) 0) =
      (Iic u).indicator (fun v => deriv g v * (u-v)) := by
    funext v
    by_cases hv : v ≤ u
    · simp [hv]
    · simp [hv, max_eq_right (sub_nonpos.mpr (le_of_not_ge hv))]
  rw [he, integral_indicator measurableSet_Iic, h0, integral_Iic_eq_integral_Iio]

private theorem areaKernel_max_pair {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) :
    (∫ z, deriv f z.1 * deriv g z.2 * max (z.1-z.2) 0 ∂lineProd) = -∫ x, f x*g x := by
  let A := fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 * max (z.1-z.2) 0
  let B := fun z : ℝ × ℝ => {z : ℝ × ℝ | z.2 < z.1}.indicator
    (fun z => deriv f z.1 * g z.2) z
  have hA : Integrable A lineProd :=
    compactProduct_integrable ((hf.continuous_deriv_one.comp continuous_fst).mul
      (hg.continuous_deriv_one.comp continuous_snd) |>.mul
      ((continuous_fst.sub continuous_snd).max continuous_const)) hfK.deriv hgK.deriv
      (fun u v hv => by rcases hv with hh | hh <;> simp [A, hh])
  have hF : Integrable (deriv f) := hf.continuous_deriv_one.integrable_of_hasCompactSupport hfK.deriv
  have hG : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgK
  have hB : Integrable B lineProd := (hF.mul_prod hG).indicator
    (measurableSet_lt measurable_snd measurable_fst)
  change (∫ z, A z ∂lineProd) = _
  rw [integral_prod _ hA]
  have hAB : (∫ u, ∫ v, A (u,v)) = ∫ u, ∫ v, B (u,v) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change (∫ v, deriv f u * deriv g v * max (u-v) 0) = ∫ v, B (u,v)
    have hB' : (fun v => B (u,v)) = (Iio u).indicator (fun v => deriv f u * g v) := by
      funext v
      by_cases hv : v < u <;> simp [B, hv]
    simp_rw [mul_assoc]
    rw [hB', integral_indicator measurableSet_Iio, integral_const_mul,
      integral_const_mul, areaKernel_max_inner hg hgK]
  rw [hAB, integral_integral hB]
  change (∫ z, B z ∂lineProd) = _
  rw [integral_prod_symm _ hB, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change (∫ u, B (u,v)) = -(f v*g v)
  have hB' : (fun u => B (u,v)) = (Ioi v).indicator (fun u => deriv f u * g v) := by
    funext u
    by_cases hu : v < u <;> simp [B, hu]
  rw [hB', integral_indicator measurableSet_Ioi, integral_mul_const,
    hfK.integral_Ioi_deriv_eq hf, neg_mul]

private theorem areaKernel_real_pair {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) :
    -(∫ z, deriv f z.1 * deriv g z.2 * areaInteriorLogitGramKernel (z.1-z.2) ∂lineProd) =
      (∫ x, f x*g x) + ∫ z, deriv f z.1 * deriv g z.2 * areaLogitKernelDecay (z.1-z.2) ∂lineProd := by
  let A := fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 * max (z.1-z.2) 0
  let D := fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 * areaLogitKernelDecay (z.1-z.2)
  have hA : Integrable A lineProd :=
    compactProduct_integrable ((hf.continuous_deriv_one.comp continuous_fst).mul
      (hg.continuous_deriv_one.comp continuous_snd) |>.mul
      ((continuous_fst.sub continuous_snd).max continuous_const)) hfK.deriv hgK.deriv
      (fun u v hv => by rcases hv with hh | hh <;> simp [A, hh])
  have hD : Integrable D lineProd :=
    compactDiagonal_integrable hf.continuous_deriv_one hg.continuous_deriv_one hfK.deriv hgK.deriv
      (by unfold areaLogitKernelDecay; fun_prop)
      (fun _ _ => areaLogitKernelDecay_integrable.integrableOn)
  have hK : (fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 *
      areaInteriorLogitGramKernel (z.1-z.2)) =ᵐ[lineProd] fun z => A z-D z :=
    interior_ae_offDiagonal.mono fun z hz => by
      change deriv f z.1 * deriv g z.2 * areaInteriorLogitGramKernel (z.1-z.2) = A z-D z
      rw [areaKernel_log_split (sub_ne_zero.mpr hz)]
      simp only [A, D, mul_sub]
  rw [integral_congr_ae hK, integral_sub hA hD]
  change -( (∫ z, A z ∂lineProd) - _) = _
  rw [show (∫ z, A z ∂lineProd) = -∫ x, f x*g x from areaKernel_max_pair hf hfK hg hgK]
  ring

private def areaFourierProfile (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

private theorem areaFourierProfile_integrable {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (areaFourierProfile f) := Complex.ofRealCLM.integrable_comp hf

private theorem areaFourierProfile_memLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (areaFourierProfile f) 2 volume := Complex.ofRealCLM.comp_memLp' hf

private abbrev angularScale := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale := by unfold angularScale; positivity

private theorem areaFourierProfile_raw (f : ℝ → ℝ) (k : ℝ) :
    𝓕 (areaFourierProfile f) k = ∫ x, cis (-(angularScale*k)*x) * (f x : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [areaFourierProfile, cis, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem areaFourierProfile_scale {f : ℝ → ℝ} (hf : Integrable f) (k : ℝ) :
    𝓕 (areaFourierProfile f) k =
      (Real.sqrt angularScale : ℂ) * transform1 f (angularScale*k) := by
  rw [areaFourierProfile_raw, transform1_of_integrable hf]
  have hs : (Real.sqrt angularScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr angularScale_pos).ne'
  field_simp [hs]

private theorem areaFourierProfile_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hi : Integrable f) (hdi : Integrable (deriv f)) (k : ℝ) :
    𝓕 (areaFourierProfile (deriv f)) k =
      ((angularScale*k : ℝ) : ℂ) * Complex.I * 𝓕 (areaFourierProfile f) k := by
  have hF : Differentiable ℝ (areaFourierProfile f) := Complex.differentiable_ofReal.comp hf
  have hD : deriv (areaFourierProfile f) = areaFourierProfile (deriv f) := funext fun x =>
    ((hf x).hasDerivAt.ofReal_comp).deriv
  have h := congrFun (Real.fourier_deriv (areaFourierProfile_integrable hi) hF
    (hD.symm ▸ areaFourierProfile_integrable hdi)) k
  rw [hD] at h
  simpa only [angularScale, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul, mul_right_comm] using h

private theorem areaFourier_plancherel {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun k => conj (𝓕 f k) * 𝓕 g k) ∧
    (∫ k, conj (𝓕 f k) * 𝓕 g k) = ∫ r, conj (f r) * g r := by
  let u := hf₂.toLp f
  let v := hg₂.toLp g
  have hA : (fun k => conj (𝓕 f k) * 𝓕 g k) =ᵐ[volume]
      fun k => ⟪(𝓕 u : Lp ℂ 2 volume) k, (𝓕 v : Lp ℂ 2 volume) k⟫_ℂ := by
    filter_upwards [line_fourier_ae_eq_L2 hf hf₂, line_fourier_ae_eq_L2 hg hg₂] with k hfk hgk
    change 𝓕 f k = (𝓕 u : Lp ℂ 2 volume) k at hfk
    change 𝓕 g k = (𝓕 v : Lp ℂ 2 volume) k at hgk
    rw [hfk, hgk, RCLike.inner_apply, mul_comm]
  have hB : (fun r => conj (f r) * g r) =ᵐ[volume] fun r => ⟪u r,v r⟫_ℂ := by
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with r hr hs
    change u r = f r at hr
    change v r = g r at hs
    rw [hr, hs, RCLike.inner_apply, mul_comm]
  refine ⟨(L2.integrable_inner (𝓕 u) (𝓕 v)).congr hA.symm, ?_⟩
  rw [integral_congr_ae hA, integral_congr_ae hB, ← L2.inner_def, ← L2.inner_def, Lp.inner_fourier_eq]

private theorem areaIntegral_ofReal {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, (f x : ℂ)) = ((∫ x, f x : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private theorem areaFourier_realPlancherel {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun k => conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k) ∧
    (∫ k, conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k) =
      ((∫ x, f x*g x : ℝ) : ℂ) := by
  obtain ⟨hi, he⟩ := areaFourier_plancherel (areaFourierProfile_integrable hf)
    (areaFourierProfile_integrable hg) (areaFourierProfile_memLp hf₂) (areaFourierProfile_memLp hg₂)
  refine ⟨hi, he.trans ?_⟩
  simpa only [areaFourierProfile, Complex.conj_ofReal, Complex.ofReal_mul, Pi.mul_apply] using
    areaIntegral_ofReal (hf₂.integrable_mul hg₂)

private theorem areaFourier_logConvolution {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) :
    let Z := fun k => conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k
    let p := fun k => angularScale*k
    Integrable (fun k => ((p k ^ 2 * areaLogitKernelMultiplier (p k) : ℝ) : ℂ) * Z k) ∧
    (∫ k, ((p k ^ 2 * areaLogitKernelMultiplier (p k) : ℝ) : ℂ) * Z k) =
      ((∫ z, deriv f z.1 * deriv g z.2 * areaLogitKernelDecay (z.1-z.2) ∂lineProd : ℝ) : ℂ) := by
  let F := areaFourierProfile (deriv f)
  let G := areaFourierProfile (deriv g)
  let L := areaFourierProfile areaLogitKernelDecay
  let C := G ⋆[ContinuousLinearMap.mul ℂ ℂ] L
  let Z := fun k => conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k
  let p := fun k => angularScale*k
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfK
  have hgI : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgK
  have hFdI : Integrable (deriv f) := hf.continuous_deriv_one.integrable_of_hasCompactSupport hfK.deriv
  have hGdI : Integrable (deriv g) := hg.continuous_deriv_one.integrable_of_hasCompactSupport hgK.deriv
  have hFI : Integrable F := areaFourierProfile_integrable hFdI
  have hGI : Integrable G := areaFourierProfile_integrable hGdI
  have hLI : Integrable L := areaFourierProfile_integrable areaLogitKernelDecay_integrable
  have hCI : Integrable C := hGI.integrable_convolution _ hLI
  have hF₂ : MemLp F 2 volume := areaFourierProfile_memLp
    (hf.continuous_deriv_one.memLp_of_hasCompactSupport hfK.deriv)
  obtain ⟨M,hM⟩ := hgK.deriv.exists_bound_of_continuous hg.continuous_deriv_one
  have hBase (u : ℝ) : Integrable (fun v => M * ‖areaLogitKernelDecay (u-v)‖) :=
    ((volume : Measure ℝ).measurePreserving_sub_left u).integrable_comp_of_integrable
      (areaLogitKernelDecay_integrable.norm.const_mul M)
  have hNorm (u v : ℝ) : ‖deriv g v * areaLogitKernelDecay (u-v)‖ ≤
      M * ‖areaLogitKernelDecay (u-v)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM v) (norm_nonneg _)
  have hD (u : ℝ) : Integrable (fun v => deriv g v * areaLogitKernelDecay (u-v)) := by
    refine (hBase u).mono' ?_ (ae_of_all _ (hNorm u))
    have hl : Measurable areaLogitKernelDecay := by unfold areaLogitKernelDecay; fun_prop
    have hm : Measurable (fun v => deriv g v * areaLogitKernelDecay (u-v)) :=
      hg.continuous_deriv_one.measurable.mul (hl.comp (measurable_const.sub measurable_id))
    exact hm.aestronglyMeasurable
  have hCre (u : ℝ) : C u = ((∫ v, deriv g v * areaLogitKernelDecay (u-v) : ℝ) : ℂ) := by
    change (∫ v, ((deriv g v : ℝ) : ℂ) * (areaLogitKernelDecay (u-v) : ℂ)) = _
    simpa only [Complex.ofReal_mul] using areaIntegral_ofReal (hD u)
  let K := M * ∫ v, ‖areaLogitKernelDecay v‖
  have hBound (u : ℝ) : ‖C u‖ ≤ K := by
    rw [hCre, Complex.norm_real]
    refine (norm_integral_le_of_norm_le (hBase u) (ae_of_all _ (hNorm u))).trans_eq ?_
    change (∫ v, M * ‖areaLogitKernelDecay (u-v)‖) = M * (∫ v, ‖areaLogitKernelDecay v‖)
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun x => ‖areaLogitKernelDecay x‖) (volume : Measure ℝ) u]
  have hC₂ : MemLp C 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hCI.aestronglyMeasurable).2
      ((hCI.norm.const_mul K).mono' (hCI.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun u => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hBound u) (norm_nonneg _)
  obtain ⟨hPi, hP⟩ := areaFourier_plancherel hFI hCI hF₂ hC₂
  have hFourier (k : ℝ) : 𝓕 C k = 𝓕 G k * (areaLogitKernelMultiplier (p k) : ℂ) := by
    rw [Real.fourier_mul_convolution_eq hGI hLI]
    have hL : 𝓕 L k = (areaLogitKernelMultiplier (p k) : ℂ) := by
      exact (areaFourierProfile_raw areaLogitKernelDecay k).trans
        (areaLogitKernelMultiplier_fourier (p k))
    rw [hL]
  have hPhase (k : ℝ) : conj (𝓕 F k) * 𝓕 C k =
      ((p k ^ 2 * areaLogitKernelMultiplier (p k) : ℝ) : ℂ) * Z k := by
    rw [hFourier]
    change conj (𝓕 (areaFourierProfile (deriv f)) k) *
      (𝓕 (areaFourierProfile (deriv g)) k * (areaLogitKernelMultiplier (p k) : ℂ)) = _
    rw [areaFourierProfile_deriv (hf.differentiable (by simp)) hfI hFdI,
      areaFourierProfile_deriv (hg.differentiable (by simp)) hgI hGdI]
    simp only [p, Z, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_pow]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hPhase] at hPi hP
  refine ⟨hPi, hP.trans ?_⟩
  let A := fun z : ℝ × ℝ => deriv f z.1 * deriv g z.2 * areaLogitKernelDecay (z.1-z.2)
  have hA : Integrable A lineProd :=
    compactDiagonal_integrable hf.continuous_deriv_one hg.continuous_deriv_one hfK.deriv hgK.deriv
      (by unfold areaLogitKernelDecay; fun_prop) (fun _ _ => areaLogitKernelDecay_integrable.integrableOn)
  rw [integral_prod _ hA, ← areaIntegral_ofReal hA.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change conj ((deriv f u : ℝ) : ℂ) * C u = ((∫ v, A (u,v) : ℝ) : ℂ)
  rw [hCre, Complex.conj_ofReal, ← Complex.ofReal_mul, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun v => by simp only [A, mul_assoc])

private theorem areaFourier_weight_scale {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (w : ℝ → ℝ) :
    let Z := fun p => (w p : ℂ) * (conj (transform1 f p) * transform1 g p)
    let V := fun k => (w (angularScale*k) : ℂ) *
      (conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k)
    (Integrable Z ↔ Integrable V) ∧ (∫ p, Z p) = ∫ k, V k := by
  let Z := fun p => (w p : ℂ) * (conj (transform1 f p) * transform1 g p)
  let V := fun k => (w (angularScale*k) : ℂ) *
      (conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k)
  have hV : V = fun k => (angularScale : ℂ) * Z (angularScale*k) := by
    funext k
    simp only [V, Z, areaFourierProfile_scale hf, areaFourierProfile_scale hg, map_mul, Complex.conj_ofReal]
    rw [show (angularScale : ℂ) = (Real.sqrt angularScale : ℂ)^2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt angularScale_pos.le]]
    ring
  change (Integrable Z ↔ Integrable V) ∧ (∫ p, Z p) = ∫ k, V k
  rw [hV]
  constructor
  · constructor
    · intro h
      exact ((integrable_comp_mul_left_iff Z angularScale_pos.ne').2 h).const_mul _
    · intro h
      have hc : (angularScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr angularScale_pos.ne'
      have h' := h.const_mul (angularScale : ℂ)⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h'
      exact (integrable_comp_mul_left_iff Z angularScale_pos.ne').1 h'
  · rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr angularScale_pos),
      Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ angularScale_pos.ne', Complex.ofReal_one, one_mul]


private theorem areaMonopoleInterior_fourier_native (c : Constants) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) :
    let Z := fun k => conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k
    let V := fun k => (areaMonopoleLogitWeight c (angularScale*k) : ℂ) * Z k
    Integrable V ∧
      (∫ k, V k) =
        ((-1 / (Real.pi*c.hbar) *
            ∫ z, deriv f z.1 * deriv g z.2 * areaInteriorLogitGramKernel (z.1-z.2) ∂lineProd : ℝ) : ℂ) +
          Complex.I * (((∫ x, deriv f x*g x) / c.hbar : ℝ) : ℂ) := by
  let Z := fun k => conj (𝓕 (areaFourierProfile f) k) * 𝓕 (areaFourierProfile g) k
  let D := fun k => (((angularScale*k)^2 * areaLogitKernelMultiplier (angularScale*k) : ℝ) : ℂ) * Z k
  let S := fun k => conj (𝓕 (areaFourierProfile (deriv f)) k) * 𝓕 (areaFourierProfile g) k
  let V := fun k => (areaMonopoleLogitWeight c (angularScale*k) : ℂ) * Z k
  let A : ℂ := (1 / (Real.pi*c.hbar) : ℝ)
  let B : ℂ := Complex.I * ((1/c.hbar : ℝ) : ℂ)
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfK
  have hgI : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgK
  have hfdI : Integrable (deriv f) := hf.continuous_deriv_one.integrable_of_hasCompactSupport hfK.deriv
  have hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfK
  have hg₂ : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgK
  have hfd₂ : MemLp (deriv f) 2 volume := hf.continuous_deriv_one.memLp_of_hasCompactSupport hfK.deriv
  obtain ⟨hZ, hZeq⟩ := areaFourier_realPlancherel hfI hgI hf₂ hg₂
  obtain ⟨hS, hSeq⟩ := areaFourier_realPlancherel hfdI hgI hfd₂ hg₂
  obtain ⟨hD, hDeq⟩ := areaFourier_logConvolution hf hfK hg hgK
  have hZ' : Integrable Z := hZ
  have hS' : Integrable S := hS
  have hD' : Integrable D := hD
  have hV : V = fun k => A*Z k + A*D k + B*S k := by
    funext k
    change (areaMonopoleLogitWeight c (angularScale*k) : ℂ) * Z k = _
    rw [areaMonopoleLogitWeight_eq_kernel]
    dsimp only [S]
    rw [areaFourierProfile_deriv (hf.differentiable (by simp)) hfI hfdI]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, A, B, D, Z]
    ring_nf
    rw [Complex.I_sq]
    ring
  change Integrable V ∧ (∫ k, V k) = _
  rw [hV]
  refine ⟨((hZ'.const_mul A).add (hD'.const_mul A)).add (hS'.const_mul B), ?_⟩
  change (∫ k, ((fun j => A * Z j) + (fun j => A * D j)) k + B * S k) = _
  rw [integral_add ((hZ'.const_mul A).add (hD'.const_mul A)) (hS'.const_mul B)]
  change (∫ k, A*Z k + A*D k) + (∫ k, B*S k) = _
  rw [integral_add (hZ'.const_mul A) (hD'.const_mul A)]
  simp_rw [integral_const_mul]
  have hZE : (∫ k, Z k) = ((∫ x, f x*g x : ℝ) : ℂ) := hZeq
  have hSE : (∫ k, S k) = ((∫ x, deriv f x*g x : ℝ) : ℂ) := hSeq
  have hDE : (∫ k, D k) =
      ((∫ z, deriv f z.1 * deriv g z.2 * areaLogitKernelDecay (z.1-z.2) ∂lineProd : ℝ) : ℂ) := hDeq
  rw [hZE, hSE, hDE, ← mul_add, ← Complex.ofReal_add, ← areaKernel_real_pair hf hfK hg hgK]
  simp only [A, B, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- The installed scalar monopole Gram is the angular Fourier pairing
on the physical logit weight. The spectral integrand is Bochner
integrable; the formula holds for every real common shift. -/
theorem areaMonopoleInteriorLogitGram_fourier {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) {f g : ℝ → ℝ} {R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfR : ∀ u, R < |u| → f u = 0)
    (hg : ContDiff ℝ ∞ g) (hgS : ∀ u, S < |u| → g u = 0) (t : ℝ) :
    let Z := fun p => (areaMonopoleLogitWeight c p : ℂ) * (conj (transform1 f p) * transform1 g p)
    Integrable Z ∧
      pairAmp (areaInteriorMonopoleOrbit B f t) (areaInteriorMonopoleOrbit B g t) = ∫ p, Z p := by
  have hfK := areaOrbit_support hfR
  have hgK := areaOrbit_support hgS
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfK
  have hgI : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgK
  obtain ⟨hVi,hVe⟩ := areaMonopoleInterior_fourier_native c hf1 hfK hg1 hgK
  obtain ⟨hI,hE⟩ := areaFourier_weight_scale hfI hgI (areaMonopoleLogitWeight c)
  refine ⟨hI.2 hVi, ?_⟩
  rw [hE, hVe]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [areaMonopoleInteriorLogitGram_re B hf hfR hg hgS t]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact areaMonopoleInteriorLogitGram_im B hf hfR hg hgS t

end QG.Scalar.Laboratory
