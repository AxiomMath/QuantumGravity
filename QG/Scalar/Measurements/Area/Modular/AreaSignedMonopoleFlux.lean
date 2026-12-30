import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole

/-! Peierls flux for the scalar signed-line extension. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Geometry
open scoped Topology ContDiff ComplexConjugate FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open private LineData LineData.mk LineData.complexMem complexProfile LineL2
  line_fourier_ae_transform1 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private flatScalarTrace_eq_radial radialFreePosition_affine_deriv
  radialPlane_cone_deriv affineRadialKernel affineRadialKernelD affineRadialKernel_hasDeriv
  radialFreePosition radialPlane phaseTime cis_add_arg annularScalar annularScalar_cutoff dipole_mark_characteristic_eq
  radialCharacteristic fourierFactor polar_complex integrable_of_support_ball
  from QG.Scalar.Measurements.Area.Modular.AreaFlux

private theorem signedLine_fourierInv_ae {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    𝓕⁻ f =ᵐ[volume] (⇑(𝓕⁻ (hf₂.toLp f) : LineL2)) := by
  let F : LineL2 := 𝓕⁻ (hf₂.toLp f)
  have hcont : Continuous (𝓕⁻ f) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf)]
    exact BoundedContinuousFunction.continuous _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp F).locallyIntegrable (by norm_num))
  intro φ hφ hc
  let Ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  change (∫ x, Ψ x * 𝓕⁻ f x) = ∫ x, Ψ x * F x
  have hcont : Continuous (fun z : ℝ × ℝ => (-(innerₗ ℝ)) z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ => -⟪z.1,z.2⟫_ℝ)
    fun_prop
  have hflip : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -⟪y,x⟫_ℝ = -⟪x,y⟫_ℝ
    rw [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) Real.continuous_fourierChar hcont hf Ψ.integrable
  rw [hflip] at h
  change (∫ k, 𝓕⁻ f k • Ψ k) = ∫ x, f x • 𝓕⁻ (⇑Ψ) x at h
  simp only [smul_eq_mul] at h
  simp_rw [mul_comm (Ψ _) (𝓕⁻ f _), h, mul_comm (f _)]
  have hT := congrArg (fun Z : TemperedDistribution ℝ ℂ => Z Ψ)
    (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at hT
  rw [← hT]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourierInv_coe]

private theorem signedTrace_deriv_fourier (c : Constants) (H : Harmonics) (I : Band)
    {z : Amp} (hz : Annular z) (r : ℝ) :
    deriv (flatScalarTrace c H I z) r =
      (H.atMode scalarMonopoleMode 0 * fourierFactor * solid.real univ) *
        (∫ k, cis (‖k‖ * (2*r - 2*I.center)) * annularScalar c z k).re := by
  let T := 2 * I.center
  let A := H.atMode scalarMonopoleMode 0
  let K := affineRadialKernelD T (-1) 0 1 r
  have h₁ := radialFreePosition_affine_deriv c hz T (-1) 0 1 r
  have h₂ : (fun u => radialFreePosition c z (T + (-1)*u) (0 + 1*u)) =
      fun u => radialFreePosition c z (T-u) u := by
    funext u
    simp [sub_eq_add_neg]
  rw [h₂] at h₁
  have hTrace : flatScalarTrace c H I z = fun u => A * radialFreePosition c z (T-u) u :=
    funext (flatScalarTrace_eq_radial c H I z)
  rw [hTrace, (h₁.const_mul A).deriv]
  have hK (k : Space3) : K k = (solid.real univ : ℂ) * cis (‖k‖ * (2*r-T)) := by
    dsimp only [K]
    rw [← (affineRadialKernel_hasDeriv T (-1) 0 1 r k).deriv]
    have hcurve : (fun u => affineRadialKernel T (-1) 0 1 u k) =
        fun u => cis (-‖k‖ * (T-u)) * radialPlane k u := by
      funext u
      simp [affineRadialKernel, phaseTime, sub_eq_add_neg]
    rw [hcurve, (radialPlane_cone_deriv k T r).deriv]
    exact dipole_mark_characteristic_eq k _
  change A * (fourierFactor * (∫ k, K k * annularScalar c z k).re) = _
  simp_rw [hK, mul_assoc, integral_const_mul, Complex.re_ofReal_mul]
  ring

private def signedProbeSpectrum (c : Constants) (I : Band) (z : Amp) (p : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun p => (p : ℂ)^2 *
    ∫ n : Angle, cis (-p * (2*I.center)) * annularScalar c z (p • n.val) ∂solid) p

private theorem signedProbeSpectrum_continuous_compact (c : Constants) (I : Band)
    {z : Amp} (hz : Annular z) :
    Continuous (signedProbeSpectrum c I z) ∧ HasCompactSupport (signedProbeSpectrum c I z) := by
  obtain ⟨hZ, _, _, _⟩ := annularScalar_cutoff c hz
  obtain ⟨_, _, a, b, ha, hab, hz⟩ := hz
  let F (p : ℝ) := (p : ℂ)^2 *
    ∫ n : Angle, cis (-p * (2*I.center)) * annularScalar c z (p • n.val) ∂solid
  have hF : Continuous F := by
    have h : Continuous (fun p : ℝ × Angle =>
        cis (-p.1 * (2*I.center)) * annularScalar c z (p.1 • p.2.val)) := by
      unfold cis
      fun_prop
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    apply (Complex.continuous_ofReal.pow _).mul
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := solid)
        (f := fun p (n : Angle) => cis (-p * (2*I.center)) *
          annularScalar c z (p • n.val)) h isCompact_univ
  have hZero (p : ℝ) (hp : 0 < p) (hpb : p ∉ Icc a b) : F p = 0 := by
    have hn (n : Angle) : ‖p • n.val‖ = p := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hp.le, mul_one]
    simp only [F]
    have he (n : Angle) : annularScalar c z (p • n.val) = 0 := by
      have hnorm : ‖p • n.val‖ ∉ Icc a b := by rwa [hn]
      simp [annularScalar, toEnergy, weightedAmp, hz _ hnorm]
    simp [he]
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_,
    HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun p hp => ?_⟩
  · by_cases hp : 0 < p
    · apply hF.continuousAt.congr
      filter_upwards [Ioi_mem_nhds hp] with t ht
      exact (indicator_of_mem ht _).symm
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hp).trans_lt ha)] with t ht
      by_cases ht₀ : 0 < t
      · rw [signedProbeSpectrum, indicator_of_mem (show t ∈ Ioi 0 from ht₀)]
        exact (hZero t ht₀ (fun hi => (not_le_of_gt (show t < a from ht)) hi.1)).symm
      · exact (indicator_of_notMem ht₀ _).symm
  · by_cases hp₀ : 0 < p
    · rw [signedProbeSpectrum, indicator_of_mem (show p ∈ Ioi 0 from hp₀)]
      exact hZero p hp₀ hp
    · exact indicator_of_notMem hp₀ _

private theorem signedTrace_deriv_radial (c : Constants) (H : Harmonics) (I : Band)
    {z : Amp} (hz : Annular z) (r : ℝ) :
    deriv (flatScalarTrace c H I z) r =
      (H.atMode scalarMonopoleMode 0 * fourierFactor * solid.real univ) *
        (∫ p, cis (2*p*r) * signedProbeSpectrum c I z p).re := by
  rw [signedTrace_deriv_fourier c H I hz]
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hco : Continuous (fun k : Space3 => cis (‖k‖ * (2*r - 2*I.center)) *
      annularScalar c z k) := by unfold cis; fun_prop
  have hi := integrable_of_support_ball (b := b) hco
    (fun k hk => by rw [hb k hk, mul_zero])
  rw [polar_complex hi]
  congr 2
  have he (p : ℝ) : cis (2*p*r) * signedProbeSpectrum c I z p =
      (Ioi (0 : ℝ)).indicator (fun p => cis (2*p*r) * ((p : ℂ)^2 *
        ∫ n : Angle, cis (-p * (2*I.center)) * annularScalar c z (p • n.val) ∂solid)) p := by
    by_cases hp : p ∈ Ioi (0 : ℝ)
    · simp [signedProbeSpectrum, indicator_of_mem hp]
    · simp [signedProbeSpectrum, indicator_of_notMem hp]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hn (n : Angle) : ‖p • n.val‖ = p := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg (le_of_lt hp), mul_one]
  simp_rw [hn, ← mul_left_comm ((p : ℂ) ^ 2) (cis (2*p*r)), ← integral_const_mul (cis (2*p*r))]
  congr 2
  funext n
  rw [← mul_assoc, ← cis_add_arg]
  congr 2
  ring

private theorem signedTrace_deriv_pair_radial (c : Constants) (H : Harmonics) (I : Band)
    {z : Amp} (hz : Annular z) {g : ℝ → ℝ} (hg : LineData g) :
    Integrable (fun r => deriv (flatScalarTrace c H I z) r * g r) ∧
      (∫ r, deriv (flatScalarTrace c H I z) r * g r) =
        (4 * H.atMode scalarMonopoleMode 0) *
          (∫ p, conj (transform1 g (2*p)) * signedProbeSpectrum c I z p).re := by
  let A := H.atMode scalarMonopoleMode 0
  let M := solid.real univ
  let W := signedProbeSpectrum c I z
  let V (k : ℝ) := W (Real.pi * k)
  let G := complexProfile g
  let u := (LineData.complexMem hg).toLp G
  obtain ⟨hC, hK⟩ := signedProbeSpectrum_continuous_compact c I hz
  have hPi : 0 < Real.pi := Real.pi_pos
  have hv : Integrable V := (integrable_comp_mul_left_iff W hPi.ne').2
    (hC.integrable_of_hasCompactSupport hK)
  have hv₂ : MemLp V 2 volume := by
    have ih : Integrable (fun p => ‖W p‖^2) := by
      simp_rw [pow_two]
      exact (hC.norm.mul hC.norm).integrable_of_hasCompactSupport hK.norm.mul_left
    exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2
      ((integrable_comp_mul_left_iff (fun p => ‖W p‖^2) hPi.ne').2 ih)
  let v := hv₂.toLp V
  have hU (r : ℝ) : 𝓕⁻ V r =
      (Real.pi⁻¹ : ℝ) • ∫ p, cis (2*p*r) * W p := by
    rw [Real.fourierInv_eq']
    change (∫ k : ℝ, Complex.exp (↑(2 * Real.pi * ⟪k,r⟫_ℝ) * Complex.I) • V k) = _
    let F (p : ℝ) := cis (2*p*r) * W p
    have h (k : ℝ) : Complex.exp (↑(2 * Real.pi * ⟪k,r⟫_ℝ) * Complex.I) • V k =
        F (Real.pi * k) := by
      simp only [F, V, cis, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm Complex.I, show 2 * Real.pi * (r * k) = 2 * (Real.pi * k) * r by ring]
    simp_rw [h]
    rw [Measure.integral_comp_mul_left _ Real.pi, abs_of_pos (inv_pos.mpr hPi)]
  have hTrace (r : ℝ) : deriv (flatScalarTrace c H I z) r =
      (A * fourierFactor * M * Real.pi) * (𝓕⁻ V r).re := by
    rw [signedTrace_deriv_radial c H I hz, hU]
    change _ = (A * fourierFactor * M * Real.pi) *
      (((Real.pi⁻¹ : ℝ) : ℂ) * ∫ p, cis (2*p*r) * W p).re
    rw [Complex.re_ofReal_mul]
    let j := (∫ p, cis (2*p*r) * W p).re
    change A * fourierFactor * M * j =
      (A * fourierFactor * M * Real.pi) * (Real.pi⁻¹ * j)
    field_simp [hPi.ne']
  let D (r : ℝ) := deriv (flatScalarTrace c H I z) r * g r
  let Z (r : ℝ) := ⟪u r, (𝓕⁻ v : LineL2) r⟫_ℂ
  have hZ : Integrable Z := L2.integrable_inner u (𝓕⁻ v : LineL2)
  have hDz : D =ᵐ[volume] fun r => (A * fourierFactor * M * Real.pi) * (Z r).re := by
    filter_upwards [signedLine_fourierInv_ae hv hv₂, (LineData.complexMem hg).coeFn_toLp (f := G)]
      with r hr hgr
    dsimp only [D, Z]
    rw [hTrace, ← show 𝓕⁻ V r = (𝓕⁻ v : LineL2) r from hr]
    have hgr' : u r = (g r : ℂ) := hgr
    simp only [hgr', RCLike.inner_apply, Complex.conj_ofReal]
    rw [mul_comm (𝓕⁻ V r), Complex.re_ofReal_mul]
    ring
  have hDi : Integrable D := ((Complex.reCLM.integrable_comp hZ).const_mul _).congr hDz.symm
  refine ⟨hDi, ?_⟩
  have hFour : (∫ r, Z r) = ⟪(𝓕 u : LineL2),v⟫_ℂ := by
    rw [← L2.inner_def, ← Lp.inner_fourier_eq u (𝓕⁻ v : LineL2), fourier_fourierInv_eq]
  have hPair : ⟪(𝓕 u : LineL2),v⟫_ℂ =
      (Real.sqrt (2*Real.pi) : ℂ) * ∫ k, conj (transform1 g ((2*Real.pi)*k)) * V k := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [line_fourier_ae_transform1 hg, hv₂.coeFn_toLp (f := V)] with k hk₁ hk₂
    have hk₁' : (𝓕 u : LineL2) k = _ := hk₁
    have hk₂' : v k = _ := hk₂
    simp only [RCLike.inner_apply, hk₁', hk₂', map_mul, Complex.conj_ofReal]
    ring
  let J (p : ℝ) := conj (transform1 g (2*p)) * W p
  have hScale : (∫ k, conj (transform1 g ((2*Real.pi)*k)) * V k) =
      (Real.pi⁻¹ : ℝ) • ∫ p, J p := by
    simp_rw [show ∀ k : ℝ, conj (transform1 g ((2*Real.pi)*k)) * V k = J (Real.pi*k) by
      intro k
      dsimp [J, V]
      rw [mul_assoc]]
    rw [Measure.integral_comp_mul_left _ Real.pi, abs_of_pos (inv_pos.mpr hPi)]
  have hNorm : fourierFactor * M * Real.sqrt (2 * Real.pi) = 4 := by
    have hq : 0 < 2 * Real.pi := by positivity
    rw [fourierFactor, Real.sqrt_eq_rpow,
      show M = 4 * Real.pi from QG.Geometry.angular_mass,
      show 4 * Real.pi = 2 * (2*Real.pi) by ring]
    calc
      _ = 4 * ((2*Real.pi)^(-3/2 : ℝ) * (2*Real.pi)^(1 : ℝ) * (2*Real.pi)^(1/2 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = 4 := by rw [← Real.rpow_add hq, ← Real.rpow_add hq]; norm_num
  change (∫ r, D r) = (4*A) * (∫ p, J p).re
  have hRe : (∫ r, (Z r).re) = (∫ r, Z r).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hZ
  rw [integral_congr_ae hDz, integral_const_mul, hRe, hFour, hPair, hScale]
  simp only [Complex.real_smul, Complex.re_ofReal_mul]
  calc
    _ = A * (fourierFactor * M * Real.sqrt (2*Real.pi)) * (∫ p, J p).re := by
      field_simp [hPi.ne']
    _ = _ := by rw [hNorm]; ring

open private gram_monopole_pair_integral from QG.Scalar.Measurements.Area.Modular.AreaFlux

private theorem signedMonopole_physical_integrand (c : Constants) (H : Harmonics)
    (I : Band) (g : ℝ → ℝ) (z : Amp) (k : Space3) :
    (c.hbar : ℂ) * conj (scalarMonopoleSignedAmp c H I g k sc) * z k sc =
      ((4 * H.atMode scalarMonopoleMode 0 : ℝ) : ℂ) * (-Complex.I) *
        (conj (transform1 g (2*‖k‖)) * cis (-‖k‖ * (2*I.center)) * annularScalar c z k) := by
  by_cases hk : k = 0
  · simp [hk, scalarMonopoleSignedAmp, sc, annularScalar]
  let p := ‖k‖
  let A := H.atMode scalarMonopoleMode 0
  let w := Real.sqrt (c.hbar * p)
  let d := Real.sqrt 2
  let u := transform1 g (2*p)
  let s := cis (p * (2*I.center))
  have hp : 0 < p := norm_pos_iff.mpr hk
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hw : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (mul_pos c.quantum hp)).ne'
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hSq : (w : ℂ)^2 = (c.hbar : ℂ) * (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg c.quantum.le hp.le)
  have hRoot : Real.sqrt (2 * c.hbar * p) = d * w := by
    dsimp only [d, w]
    rw [mul_assoc, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have hconj : conj s = cis (-p * (2*I.center)) := by
    unfold s cis
    rw [← Complex.exp_conj]
    push_cast
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_mul, mul_neg]
  change (c.hbar : ℂ) * conj (((4 * A : ℝ) : ℂ) * Complex.I * s * u /
    Real.sqrt (2 * c.hbar * p)) * z k sc = ((4 * A : ℝ) : ℂ) * (-Complex.I) *
      (conj u * cis (-p * (2*I.center)) *
        ((w : ℂ) * z k sc / ((d * p : ℝ) : ℂ)))
  rw [hRoot, ← hconj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
  field_simp [hp', hw, hd]
  rw [hSq]
  ring

/-- The signed monopole has the whole-line Peierls pairing on the literal
flat ray against every annular free probe, with an absolutely integrable
flux density. -/
theorem scalarMonopoleSignedAmp_flux (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0))
    {z : Amp} (hz : Annular z) :
    Integrable (fun r => deriv (flatScalarTrace c H I z) r * g r) ∧
      (∫ r, deriv (flatScalarTrace c H I z) r * g r) =
        c.hbar * (pairAmp z (scalarMonopoleSignedAmp c H I g)).im := by
  let A := H.atMode scalarMonopoleMode 0
  let a := scalarMonopoleSignedAmp c H I g
  let D (k : Space3) := conj (a k sc) * z k sc
  let R (k : Space3) := conj (transform1 g (2*‖k‖)) *
    cis (-‖k‖ * (2*I.center)) * annularScalar c z k
  let B : ℂ := ((4 * A : ℝ) : ℂ) * (-Complex.I)
  have ha := scalarMonopoleSignedAmp_amplitude c H I hg
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  have hTrace := signedTrace_deriv_pair_radial c H I hz (LineData.mk h₁ h₂ h₃ h₄ h₅ h₆)
  refine ⟨hTrace.1, ?_⟩
  have hA : A ≠ 0 := by
    intro hA
    have h := H.orthogonal scalarMonopoleMode.degree scalarMonopoleMode.degree
      scalarMonopoleMode.component scalarMonopoleMode.component
    simp only [eq_self, and_self, ite_true] at h
    change (∫ n : Angle, H.atMode scalarMonopoleMode n.val *
      H.atMode scalarMonopoleMode n.val ∂solid) = 1 at h
    simp_rw [degreeZero_harmonic_eq H, ← show A = H.atMode scalarMonopoleMode 0 from rfl, hA,
      zero_mul, integral_zero] at h
    exact zero_ne_one h
  have hB : B ≠ 0 := by simp [B, hA, Complex.I_ne_zero]
  have hD : Integrable D :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (ha.1 sc)).integrable_mul (hz.1.1 sc)
  have he (k : Space3) : (c.hbar : ℂ) * D k = B * R k := by
    rw [← mul_assoc]
    exact signedMonopole_physical_integrand c H I g z k
  have hR : Integrable R := by
    apply (hD.const_mul (B⁻¹ * (c.hbar : ℂ))).congr
    exact ae_of_all _ fun k => by
      change (B⁻¹ * (c.hbar : ℂ)) * D k = R k
      rw [mul_assoc, he, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  have hRadial : (∫ k, R k) =
      ∫ p, conj (transform1 g (2*p)) * signedProbeSpectrum c I z p := by
    rw [polar_complex hR]
    have h (p : ℝ) : conj (transform1 g (2*p)) * signedProbeSpectrum c I z p =
        (Ioi (0 : ℝ)).indicator (fun p => conj (transform1 g (2*p)) * ((p : ℂ)^2 *
          ∫ n : Angle, cis (-p * (2*I.center)) * annularScalar c z (p • n.val) ∂solid)) p := by
      by_cases hp : p ∈ Ioi (0 : ℝ)
      · simp [signedProbeSpectrum, indicator_of_mem hp]
      · simp [signedProbeSpectrum, indicator_of_notMem hp]
    simp_rw [h]
    rw [integral_indicator measurableSet_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    have hn (n : Angle) : ‖p • n.val‖ = p := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg (le_of_lt hp), mul_one]
    simp only [R]
    simp_rw [hn, mul_assoc, integral_const_mul]
    ring
  have hPair : (c.hbar : ℂ) * pairAmp a z = B * (∫ k, R k) := by
    rw [gram_monopole_pair_integral (scalarMonopoleSignedAmp_tt c H I g)]
    change (c.hbar : ℂ) * (∫ k, D k) = _
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ he)
  have hi := congrArg Complex.im hPair
  rw [Complex.im_ofReal_mul, ← QG.Boson.pair_conj z a, Complex.conj_im] at hi
  simp only [B, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im, neg_zero, mul_zero, zero_mul,
    sub_zero, add_zero, mul_neg, mul_one] at hi
  rw [hTrace.2, ← hRadial]
  linarith

/-- Annular Peierls testing determines the signed monopole amplitude uniquely
up to almost-everywhere equality in spatial momentum. -/
theorem scalarMonopoleSignedAmp_unique (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0))
    {f : Amp} (hf : Amplitude f)
    (hflux : ∀ z, Annular z →
      (∫ r, deriv (flatScalarTrace c H I z) r * g r) = c.hbar * (pairAmp z f).im) :
    f =ᵐ[volume] scalarMonopoleSignedAmp c H I g := by
  apply amplitude_eq_of_annular_im hf (scalarMonopoleSignedAmp_amplitude c H I hg)
  intro z hz
  exact mul_left_cancel₀ c.quantum.ne'
    ((hflux z hz).symm.trans (scalarMonopoleSignedAmp_flux c H I hg hz).2)

end QG.Scalar.Laboratory
