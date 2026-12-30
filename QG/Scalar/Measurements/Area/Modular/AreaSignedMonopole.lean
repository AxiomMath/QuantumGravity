import QG.Scalar.Measurements.Area.Modular.AreaFlux
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-! The literal scalar monopole extension on the signed affine line. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Geometry
open scoped Topology ContDiff ComplexConjugate FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open private LineData LineData.mk LineData.complexMem LineData.complexDerivMem
  LineData.fourierDeriv complexProfile LineL2 fourier_deriv_improper
  line_fourier_ae_transform1 line_half_pairing smoothList_line_data
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private gram_transform_amplitude gram_monopole_tensors_zero gram_monopole_pair_integral
  polar_complex from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- The inverse in momentum coordinates for degree zero, at the same Cauchy
mark as the compact-band construction. The tensor components vanish. -/
def scalarMonopoleSignedAmp (c : Constants) (H : Harmonics) (I : Band)
    (f : ℝ → ℝ) (k : Space3) : Fibre :=
  Sum.elim (fun _ => 0) (fun _ =>
    ((4 * H.atMode scalarMonopoleMode 0 : ℝ) : ℂ) * Complex.I *
      cis (‖k‖ * (2 * I.center)) * transform1 f (2 * ‖k‖) /
      Real.sqrt (2 * c.hbar * ‖k‖))

@[simp] theorem scalarMonopoleSignedAmp_tt (c : Constants) (H : Harmonics) (I : Band)
    (f : ℝ → ℝ) (k : Space3) (i j : Axis) :
    scalarMonopoleSignedAmp c H I f k (tt i j) = 0 := rfl

private theorem scalarMonopoleSignedAmp_compact (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    scalarMonopoleSignedAmp c H I g =
      amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs) := by
  funext k i
  rcases i with ⟨i, j⟩ | ⟨⟨⟩⟩
  · exact (gram_monopole_tensors_zero c H I hg hs k i j).symm
  · exact (gram_transform_amplitude c H I hg hs k).symm

private theorem signedTransform1_measurable {f : ℝ → ℝ} (hf : LineData f) :
    Measurable (transform1 f) := by
  obtain ⟨hs, _, _, hi, hp, hn⟩ := hf
  let Q (ξ : ℝ) : ℂ := 𝓕 (complexProfile (deriv f)) (ξ / (2 * Real.pi)) /
    (((ξ : ℂ) * Complex.I) * Real.sqrt (2 * Real.pi))
  have hcont : Continuous (𝓕 (complexProfile (deriv f))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hi)
  have hMeas : Measurable Q := by
    unfold Q
    fun_prop
  have he : transform1 f = ({0} : Set ℝ).piecewise (fun _ => transform1 f 0) Q := by
    funext ξ
    by_cases h : ξ = 0
    · simp [h]
    · simp only [Set.piecewise, Set.mem_singleton_iff, h, ite_false]
      apply (eq_div_iff ?_).2
      · rw [mul_comm]
        exact (fourier_deriv_improper hs hi hp hn h).symm
      · exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne')
  rw [he]
  exact measurable_const.piecewise (measurableSet_singleton _) hMeas

/-- On Lebesgue measure the positive-frequency monopole products are genuinely
integrable, including profiles with reciprocal tails. -/
private theorem signedTransform1_product {f g : ℝ → ℝ} (hf : LineData f) (hg : LineData g) :
    Integrable (fun ξ : ℝ => (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ) := by
  let q : ℝ := 2 * Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  let Z (ξ : ℝ) := (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  let u := (LineData.complexDerivMem hf).toLp (complexProfile (deriv f))
  let v := (LineData.complexMem hg).toLp (complexProfile g)
  let W (k : ℝ) := ⟪(𝓕 u : LineL2) k, (𝓕 v : LineL2) k⟫_ℂ
  have hW : Integrable W := L2.integrable_inner (𝓕 u : LineL2) (𝓕 v : LineL2)
  have hZ : (fun k => Z (q*k)) =ᵐ[volume] fun k => Complex.I / (q : ℂ) * W k := by
    filter_upwards [LineData.fourierDeriv hf, line_fourier_ae_transform1 hf, line_fourier_ae_transform1 hg]
      with k hk₁ hk₂ hk₃
    have hSq : ((Real.sqrt q : ℝ) : ℂ)^2 = q := by exact_mod_cast Real.sq_sqrt hq.le
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    change (𝓕 u : LineL2) k = _ at hk₁
    change (𝓕 v : LineL2) k = _ at hk₃
    simp only [W, RCLike.inner_apply, hk₁, hk₂, hk₃, ← show q = 2*Real.pi from rfl, Z,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    field_simp [hq']
    ring_nf
    rw [Complex.I_sq, hSq]
    ring
  exact (integrable_comp_mul_left_iff Z hq.ne').1
    ((hW.const_mul (Complex.I/(q : ℂ))).congr hZ.symm)

private theorem signedMonopole_phase_norm (t : ℝ) : ‖Complex.I * cis t‖ = 1 := by
  rw [norm_mul, Complex.norm_I, one_mul]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem signedMonopole_scalar_norm_sq (c : Constants) (H : Harmonics) (I : Band)
    (g : ℝ → ℝ) {k : Space3} (hk : 0 < ‖k‖) :
    ‖scalarMonopoleSignedAmp c H I g k sc‖ ^ 2 =
      (8 * (H.atMode scalarMonopoleMode 0)^2 / c.hbar) *
        (‖transform1 g (2 * ‖k‖)‖ ^ 2 / ‖k‖) := by
  let A := H.atMode scalarMonopoleMode 0
  let U := transform1 g (2 * ‖k‖)
  let t := ‖k‖ * (2 * I.center)
  have hs : 0 ≤ 2 * c.hbar * ‖k‖ := by positivity [c.quantum]
  change ‖((4 * A : ℝ) : ℂ) * Complex.I * cis t * U /
    Real.sqrt (2 * c.hbar * ‖k‖)‖ ^ 2 = _
  rw [mul_assoc ((4 * A : ℝ) : ℂ)]
  rw [norm_div, norm_mul, norm_mul, signedMonopole_phase_norm, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hs]
  field_simp [c.quantum.ne', hk.ne']
  ring

private theorem signedMonopole_weighted_radial {g : ℝ → ℝ} (hg : LineData g) :
    IntegrableOn (fun r : ℝ => r * ‖transform1 g (2*r)‖ ^ 2) (Ioi 0) := by
  let Z := fun ξ : ℝ => (ξ : ℂ) * conj (transform1 g ξ) * transform1 g ξ
  have hZ : Integrable Z := signedTransform1_product hg hg
  have h := (integrable_comp_mul_left_iff (fun ξ => (Z ξ).re) (by norm_num : (2 : ℝ) ≠ 0)).2
    (Complex.reCLM.integrable_comp hZ)
  have hi : Integrable (fun r : ℝ => (1/2 : ℝ) * (Z (2*r)).re) := h.const_mul _
  refine hi.integrableOn.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only [Z]
  rw [mul_assoc, Complex.conj_mul']
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem memLp_radial_of_sq {a : Space3 → ℂ} (ha : Measurable a)
    {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    (h : ∀ r > 0, ∀ n : Angle, r^2 * ‖a (r • n.val)‖^2 = ‖W r‖) :
    MemLp a 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2
  refine ⟨(ha.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ k, ENNReal.ofReal ‖‖a k‖ ^ 2‖) < ⊤
  have hm : Measurable (fun k => ENNReal.ofReal ‖‖a k‖ ^ 2‖) :=
    ENNReal.measurable_ofReal.comp (ha.norm.pow_const 2).norm
  rw [QG.Scalar.Scattering.lintegral_momentum_polar hm]
  have he (n : Angle) : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r^2) * ENNReal.ofReal ‖‖a (r • n.val)‖^2‖) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖W r‖ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg r), h r hr n]
  simp_rw [he, lintegral_const]
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm _).1 hW.hasFiniteIntegral)
    (measure_lt_top _ _)

private theorem signedMonopole_measurable (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : LineData g) :
    Measurable (fun k => scalarMonopoleSignedAmp c H I g k sc) := by
  have hT := signedTransform1_measurable hg
  change Measurable (fun k : Space3 => ((4 * H.atMode scalarMonopoleMode 0 : ℝ) : ℂ) * Complex.I *
    cis (‖k‖ * (2 * I.center)) * transform1 g (2 * ‖k‖) /
    Real.sqrt (2 * c.hbar * ‖k‖))
  unfold cis
  fun_prop

/-- Square integrability over spatial momentum with the literal transverse
screen, for the entire signed-line Fourier domain. -/
theorem scalarMonopoleSignedAmp_amplitude (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0)) :
    Amplitude (scalarMonopoleSignedAmp c H I g) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  let h : LineData g := LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
  let A := H.atMode scalarMonopoleMode 0
  constructor
  · intro i
    rcases i with ⟨i, j⟩ | ⟨⟨⟩⟩
    · exact MemLp.zero
    · let W := fun r : ℝ => (8 * A^2 / c.hbar) * (r * ‖transform1 g (2*r)‖^2)
      have hW : IntegrableOn W (Ioi 0) := (signedMonopole_weighted_radial h).const_mul _
      refine memLp_radial_of_sq (signedMonopole_measurable c H I h) hW ?_
      intro r hr n
      have hAng : ‖r • n.val‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hr.le, mul_one]
      change r^2 * ‖scalarMonopoleSignedAmp c H I g (r • n.val) sc‖ ^ 2 = ‖W r‖
      rw [signedMonopole_scalar_norm_sq c H I g (by rwa [hAng]), hAng,
        Real.norm_of_nonneg (by dsimp [W]; positivity [c.quantum])]
      dsimp [W, A]
      field_simp [hr.ne']
  · exact ae_of_all _ fun k => by simp [Screen]

private theorem signedMonopole_sqFrequency_integrable {g : ℝ → ℝ} (hg : LineData g) :
    Integrable (fun ξ : ℝ => ξ ^ 2 * ‖transform1 g ξ‖ ^ 2) := by
  let q : ℝ := 2 * Real.pi
  let u := (LineData.complexDerivMem hg).toLp (complexProfile (deriv g))
  let W (ξ : ℝ) := ξ ^ 2 * ‖transform1 g ξ‖ ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hU : Integrable (fun k => ‖(𝓕 u : LineL2) k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).1 (Lp.memLp _)
  have hEq : (fun k => W (q*k)) =ᵐ[volume] fun k => q⁻¹ * ‖(𝓕 u : LineL2) k‖ ^ 2 := by
    filter_upwards [LineData.fourierDeriv hg, line_fourier_ae_transform1 hg] with k h₁ h₂
    change (𝓕 u : LineL2) k = _ at h₁
    simp only [h₁, h₂, ← show q = 2 * Real.pi from rfl, W, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq.le]
    field_simp [hq.ne']
    simp [Real.norm_eq_abs, sq_abs, mul_comm]
  exact (integrable_comp_mul_left_iff W hq.ne').1 ((hU.const_mul q⁻¹).congr hEq.symm)

/-- Finite homogeneous bulk energy for the scalar monopole on the full signed
line domain. The (L^2) derivative supplies the second power of frequency. -/
theorem scalarMonopoleSignedAmp_energy (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0)) :
    Amplitude (toEnergy c (scalarMonopoleSignedAmp c H I g)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  let h : LineData g := LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
  let A := H.atMode scalarMonopoleMode 0
  have hme : Measurable (fun k => toEnergy c (scalarMonopoleSignedAmp c H I g) k sc) := by
    have hm := signedMonopole_measurable c H I h
    change Measurable (fun k : Space3 => Real.sqrt (c.hbar * ‖k‖) •
      scalarMonopoleSignedAmp c H I g k sc)
    fun_prop
  constructor
  · intro i
    rcases i with ⟨i, j⟩ | ⟨⟨⟩⟩
    · change MemLp (fun k => Real.sqrt (c.hbar * ‖k‖) •
        scalarMonopoleSignedAmp c H I g k (tt i j)) 2 volume
      simp [scalarMonopoleSignedAmp_tt]
    · let W := fun r : ℝ => (8 * A^2) * (r^2 * ‖transform1 g (2*r)‖^2)
      have hW : IntegrableOn W (Ioi 0) := by
        have hi := (integrable_comp_mul_left_iff (fun ξ => ξ^2 * ‖transform1 g ξ‖^2)
          (by norm_num : (2 : ℝ) ≠ 0)).2 (signedMonopole_sqFrequency_integrable h)
        have he : W = fun r => (2 * A^2) * ((2*r)^2 * ‖transform1 g (2*r)‖^2) := by
          funext r
          dsimp [W]
          ring
        rw [he]
        exact (hi.const_mul _).integrableOn
      refine memLp_radial_of_sq hme hW ?_
      intro r hr n
      have hAng : ‖r • n.val‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hr.le, mul_one]
      change r^2 * ‖Real.sqrt (c.hbar * ‖r • n.val‖) •
        scalarMonopoleSignedAmp c H I g (r • n.val) sc‖^2 = ‖W r‖
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity [c.quantum]),
        signedMonopole_scalar_norm_sq c H I g (by rwa [hAng]), hAng,
        Real.norm_of_nonneg (by dsimp [W]; positivity)]
      dsimp [W, A]
      field_simp [c.quantum.ne', hr.ne']
  · exact ae_of_all _ fun k => by simp [Screen, toEnergy, weightedAmp]

/-- The full complex Gram of two signed scalar monopoles, at the physical mark. -/
theorem scalarMonopoleSignedAmp_gram (c : Constants) (H : Harmonics) (I : Band)
    {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0))
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0)) :
    pairAmp (scalarMonopoleSignedAmp c H I f) (scalarMonopoleSignedAmp c H I g) =
      2 * modeFourierPair (scalarMonopole f) (scalarMonopole g) scalarMonopoleMode /
        c.hbar := by
  let A := H.atMode scalarMonopoleMode 0
  let M := solid.real univ
  let F := scalarMonopoleSignedAmp c H I f
  let G := scalarMonopoleSignedAmp c H I g
  let Q (ξ : ℝ) := (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  have hAF := scalarMonopoleSignedAmp_amplitude c H I hf
  have hAG := scalarMonopoleSignedAmp_amplitude c H I hg
  have hi : Integrable (fun k => conj (F k sc) * G k sc) :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hAF.1 sc)).integrable_mul (hAG.1 sc))
  have hA : A^2 * M = 1 := by
    have h := H.orthogonal scalarMonopoleMode.degree scalarMonopoleMode.degree
      scalarMonopoleMode.component scalarMonopoleMode.component
    simp only [eq_self, and_self, ite_true] at h
    change (∫ n : Angle, H.atMode scalarMonopoleMode n.val *
      H.atMode scalarMonopoleMode n.val ∂solid) = 1 at h
    simp_rw [degreeZero_harmonic_eq H] at h
    rw [integral_const, smul_eq_mul] at h
    change M * (A * A) = 1 at h
    rwa [pow_two, mul_comm]
  have hTerm (r : ℝ) (hr : 0 < r) (n : Angle) :
      conj (F (r • n.val) sc) * G (r • n.val) sc =
      ((8*A^2/c.hbar : ℝ) : ℂ) / (r : ℂ) * (conj (transform1 f (2*r)) * transform1 g (2*r)) := by
    have hAng : ‖r • n.val‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hr.le, mul_one]
    let phase := Complex.I * cis (r * (2*I.center))
    have hPhaseNorm : ‖phase‖ = 1 := by
      change ‖Complex.I * cis (r * (2*I.center))‖ = 1
      rw [norm_mul, Complex.norm_I, one_mul]
      exact Complex.norm_exp_I_mul_ofReal _
    have hPhase : conj phase * phase = 1 := by
      rw [Complex.conj_mul', hPhaseNorm]
      norm_num
    have hq : 0 < 2*c.hbar*r := mul_pos (mul_pos (by norm_num) c.quantum) hr
    have hden : ((Real.sqrt (2*c.hbar*r) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hq).ne'
    have hC : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hSq : ((Real.sqrt (2*c.hbar*r) : ℝ) : ℂ)^2 = 2 * (c.hbar : ℂ) * (r : ℂ) := by
      exact_mod_cast Real.sq_sqrt hq.le
    dsimp only [F, G, scalarMonopoleSignedAmp, sc, Sum.elim_inr]
    rw [hAng]
    let d : ℂ := Real.sqrt (2*c.hbar*r)
    let K : ℂ := (4 * A : ℝ)
    let U := transform1 f (2*r)
    let V := transform1 g (2*r)
    change conj ((K * Complex.I * cis (r*(2*I.center))) * U / d) *
      ((K * Complex.I * cis (r*(2*I.center))) * V / d) = _
    rw [show K * Complex.I * cis (r * (2*I.center)) = K * phase by simp only [phase, mul_assoc] ]
    have hcK : conj K = K := Complex.conj_ofReal _
    have hcd : conj d = d := Complex.conj_ofReal _
    have hdenEq : d ≠ 0 := hden
    have hSqEq : d^2 = 2 * (c.hbar : ℂ) * (r : ℂ) := hSq
    calc
      _ = (K^2 / d^2) * (conj phase * phase) * (conj U * V) := by
        simp only [map_div₀, map_mul, hcK, hcd]
        field_simp [hdenEq]
      _ = _ := by
        rw [hPhase, mul_one, hSqEq]
        dsimp only [K, U, V]
        push_cast
        field_simp [hR, hC]
        ring
  change pairAmp F G = _
  rw [gram_monopole_pair_integral (scalarMonopoleSignedAmp_tt c H I f), polar_complex hi]
  have hOuter : (∫ r in Ioi (0 : ℝ), (r : ℂ)^2 *
      ∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
        (4 / (c.hbar : ℂ)) * ∫ r in Ioi (0 : ℝ), Q (2*r) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    have hInner : (∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
        (M : ℂ) * (((8 * A^2 / c.hbar : ℝ) : ℂ) / (r : ℂ) *
          (conj (transform1 f (2*r)) * transform1 g (2*r))) := by
      simp_rw [hTerm r hr', integral_const, Complex.real_smul]
      rfl
    dsimp only
    rw [hInner]
    have hA' : (A : ℂ)^2 * (M : ℂ) = 1 := by exact_mod_cast hA
    let Z := conj (transform1 f (2*r)) * transform1 g (2*r)
    have hQ : Q (2*r) = (2 : ℂ) * (r : ℂ) * Z := by
      dsimp only [Q, Z]
      push_cast
      ring
    rw [hQ]
    change (r : ℂ)^2 * ((M : ℂ) *
      ((((8 * A^2 / c.hbar : ℝ) : ℂ) / (r : ℂ)) * Z)) =
        (4 / (c.hbar : ℂ)) * ((2 : ℂ) * (r : ℂ) * Z)
    have hC : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
    calc
      _ = (8 / (c.hbar : ℂ)) * ((A : ℂ)^2 * (M : ℂ)) * (r : ℂ) * Z := by
        push_cast
        field_simp [hC, hR]
      _ = _ := by rw [hA', mul_one]; ring
  rw [hOuter, integral_comp_mul_left_Ioi Q 0 (by norm_num : (0 : ℝ) < 2)]
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, modeFourierPair,
    scalarMonopole_at_mode, Q]
  ring

/-- The compact operand is the actual installed monopole test. -/
theorem scalarMonopoleSignedAmp_test_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0))
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarMonopole g) I.range) :
    pairAmp (scalarMonopoleSignedAmp c H I f) (B.test (scalarMonopole g)) =
      2 * modeFourierPair (scalarMonopole f) (scalarMonopole g) scalarMonopoleMode /
        c.hbar := by
  have h := (smoothList_line_data hY scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at h
  obtain ⟨hs₁, hm, hdm, hdi, hp, hn⟩ := h
  have he := (scalarMonopoleFullBand_admitted B hg hs hY).1
  rw [← scalarMonopoleSignedAmp_compact] at he
  have hPair : pairAmp (scalarMonopoleSignedAmp c H I f) (B.test (scalarMonopole g)) =
      pairAmp (scalarMonopoleSignedAmp c H I f) (scalarMonopoleSignedAmp c H I g) :=
    by
        rw [gram_monopole_pair_integral (scalarMonopoleSignedAmp_tt c H I f),
          gram_monopole_pair_integral (scalarMonopoleSignedAmp_tt c H I f)]
        apply integral_congr_ae
        filter_upwards [he] with k hk
        exact congrArg (fun v : Fibre => conj (scalarMonopoleSignedAmp c H I f k sc) * v sc) hk
  rw [hPair]
  exact scalarMonopoleSignedAmp_gram c H I hf ⟨hs₁, hm, hdm, hdi, hp, hn⟩

/-- A signed scalar monopole whose derivative vanishes on the open band
commutes with every installed compact monopole test on that band. -/
theorem scalarMonopoleSignedAmp_test_im_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0))
    (hf' : ∀ r ∈ I.range, deriv f r = 0)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarMonopole g) I.range) :
    (pairAmp (scalarMonopoleSignedAmp c H I f) (B.test (scalarMonopole g))).im = 0 := by
  have h := (smoothList_line_data hY scalarMonopoleMode).1
  rw [scalarMonopole_at_mode] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  have hp := (line_half_pairing (LineData.mk h₁ h₂ h₃ h₄ h₅ h₆) h).1
  have hzero (r : ℝ) : deriv f r * g r = 0 := by
    by_cases hr : r ∈ I.range
    · rw [hf' r hr, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hr (hs ht)), mul_zero]
  simp only [hzero, integral_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hp
  rw [scalarMonopoleSignedAmp_test_gram B ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ hg hs hY]
  simp [modeFourierPair, Complex.div_ofReal_im, Complex.mul_im, hp]

/-- Restrict the two-translate bulk formula to the literal signed ray.
The affine-radius profile is determined up to its value at the vertex. -/
theorem scalarRadialWave_signedRay (H : Harmonics) (I : Band) (g : ℝ → ℝ)
    (r : ℝ) (j : ModeIndex) :
    r * readScalar H j (fun _ => scalarRadialWave H I g (2 * I.center - r) r) =
      if j.degree = 0 ∧ j.component.val = 0 then g r - g 0 else 0 := by
  by_cases hr : r = 0
  · simp [hr]
  have harg₁ : (2 * I.center + r - (2 * I.center - r)) / 2 = r := by ring
  have harg₂ : (2 * I.center - r - (2 * I.center - r)) / 2 = 0 := by ring
  rw [scalarRadialWave, harg₁, harg₂]
  have he : readScalar H j
      (fun _ => H.atMode scalarMonopoleMode 0 * ((g r - g 0) / r)) =
      ((g r - g 0) / r) *
        ∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid := by
    rw [readScalar, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by dsimp only; rw [degreeZero_harmonic_eq H n.val]; ring
  rw [he]
  have horth := H.orthogonal 0 j.degree scalarMonopoleMode.component j.component
  change (∫ n : Angle, H.atMode scalarMonopoleMode n.val * H.atMode j n.val ∂solid) =
    if 0 = j.degree ∧ 0 = j.component.val then 1 else 0 at horth
  rw [horth]
  by_cases hj : j.degree = 0 ∧ j.component.val = 0
  · rw [ite_eq_left hj, ite_eq_left ⟨hj.1.symm, hj.2.symm⟩, mul_one, mul_div_cancel₀ _ hr]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj ⟨h.1.symm, h.2.symm⟩), mul_zero, mul_zero]

end QG.Scalar.Laboratory
