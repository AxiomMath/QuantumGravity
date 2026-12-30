import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Tip moments and the exact smooth-energy domain on the five scalar quadrupoles. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate Interval FourierTransform SchwartzMap ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipole_g_zero weightedDipoleRadial weightedDipoleRadial_measurable
  weightedDipoleRadial_normSq schwartz_dipole_radial from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private quadrupole_profile_smooth quadrupole_profile_right quadrupole_profile_zero
  cutConeLine cutConeLine_integrable cutConeLine_fourier_deriv
  weightedQuadrupoleRadial_eq from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy
open private quadrupoleLift quadrupoleLift_amplitude quadrupoleLift_polar
  quadrupoleAngular_orthonormal from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAmplitude

/-- The two relevant tip coefficients use exponents two and three. -/
def scalarQuadrupoleTipMoment (I : Band) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ r in 0..(2*I.center), g r / r^n

private theorem quadrupole_tip_derivatives (I : Band) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) :
    let u := scalarQuadrupoleRadialProfile (2*I.center) g
    deriv u 0 = 6 * scalarQuadrupoleTipMoment I g 2 ∧
      deriv (deriv u) 0 = -24 * scalarQuadrupoleTipMoment I g 3 := by
  let a := scalarQuadrupoleTipMoment I g 2
  let b := scalarQuadrupoleTipMoment I g 3
  let u := scalarQuadrupoleRadialProfile (2*I.center) g
  let P (x : ℝ) := 6*a*x - 12*b*x^2
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have he : u =ᶠ[𝓝 (0 : ℝ)] P := by
    filter_upwards [Iio_mem_nhds hA] with r hr
    rw [show u r = _ from scalarQuadrupoleRadialProfile_tip I hg hs hr.le]
    unfold P a b scalarQuadrupoleTipMoment
    ring
  have hp : deriv P = fun r => 6*a - 24*b*r := by
    funext r
    have hd := ((hasDerivAt_id' r).const_mul (6*a)).sub
      (((hasDerivAt_id' r).pow 2).const_mul (12*b))
    rw [show deriv P r = _ from hd.deriv]
    ring
  have hpp : deriv (deriv P) 0 = -24 * b := by
    rw [hp]
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (24*b)).const_sub (6*a)
    simpa only [mul_one, neg_mul] using h.deriv
  change deriv u 0 = 6*a ∧ deriv (deriv u) 0 = -24*b
  rw [he.deriv_eq, he.deriv.deriv_eq, hpp, hp]
  simp

/-- With both tip moments zero, the complete positive-ray line extended
by zero is smooth with compact support inside the closed original band. -/
theorem scalarQuadrupoleLine_smoothCompact_of_tipMoments_zero {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (h₂ : scalarQuadrupoleTipMoment I g 2 = 0) (h₃ : scalarQuadrupoleTipMoment I g 3 = 0) :
    ContDiff ℝ ∞ (scalarQuadrupoleLine I g) ∧ HasCompactSupport (scalarQuadrupoleLine I g) := by
  let T := 2*I.center
  let u := scalarQuadrupoleRadialProfile T g
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hleft {r : ℝ} (hr : r ≤ I.A) : u r = 0 := by
    have he := scalarQuadrupoleRadialProfile_tip I hg.continuous hs hr
    change u r = 6 * r * scalarQuadrupoleTipMoment I g 2 -
      12 * r^2 * scalarQuadrupoleTipMoment I g 3 at he
    simpa only [h₂, h₃, mul_zero, sub_self] using he
  have he : scalarQuadrupoleLine I g = u := by
    funext r
    change (Ioc 0 T).indicator u r = u r
    by_cases hr : r ∈ Ioc 0 T
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr]
      by_cases hr₀ : r ≤ 0
      · exact (hleft (hr₀.trans hA.le)).symm
      · have ht : T < r := lt_of_not_ge fun h => hr ⟨lt_of_not_ge hr₀, h⟩
        exact (quadrupole_profile_right I hs (hB.trans ht).le).symm
  rw [he]
  refine ⟨quadrupole_profile_smooth I hg hs,
    HasCompactSupport.intro (isCompact_Icc (a := I.A) (b := I.B)) ?_⟩
  intro r hr
  by_cases h : I.A ≤ r
  · exact quadrupole_profile_right I hs (le_of_not_ge fun hb => hr ⟨h, hb⟩)
  · exact hleft (le_of_not_ge h)

private theorem transform1_atTop_zero {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (transform1 f) atTop (𝓝 0) := by
  let q : ℝ := 2*Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  let G (x : ℝ) := (f x : ℂ)
  have h := (Real.zero_at_infty_fourier G).comp
    ((tendsto_id.atTop_div_const hq).mono_right atTop_le_cocompact)
  have he (ξ : ℝ) : transform1 f ξ =
      (𝓕 G) (ξ / q) / (Real.sqrt (2*Real.pi) : ℂ) := by
    rw [transform1_of_integrable hf, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      have hph : -2 * Real.pi * r * (ξ / q) = -ξ*r := by dsimp [q]; field_simp [Real.pi_ne_zero]
      simp only [hph, cis, G, smul_eq_mul, mul_comm Complex.I]
  rw [show transform1 f = (fun ξ => (𝓕 G) (ξ / q) / (Real.sqrt (2*Real.pi) : ℂ))
    from funext he]
  simpa only [Function.comp_apply, id_eq, zero_div] using
    h.div_const (Real.sqrt (2*Real.pi) : ℂ)

private theorem quadrupole_endpoint_cut_derivs (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    let T := 2*I.center
    let u := scalarQuadrupoleRadialProfile T g
    let D := (Real.sqrt (2*Real.pi) : ℂ)
    ∀ ξ : ℝ,
      (Complex.I * (ξ : ℂ))^2 * transform1 (scalarQuadrupoleLine I g) ξ =
        (6 * (scalarQuadrupoleTipMoment I g 2 : ℂ)) / D +
          transform1 (cutConeLine T (deriv (deriv u))) ξ ∧
      (scalarQuadrupoleTipMoment I g 2 = 0 →
        (Complex.I * (ξ : ℂ))^3 * transform1 (scalarQuadrupoleLine I g) ξ =
          (-24 * (scalarQuadrupoleTipMoment I g 3 : ℂ)) / D +
            transform1 (cutConeLine T (deriv (deriv (deriv u)))) ξ) := by
  let T := 2*I.center
  let u := scalarQuadrupoleRadialProfile T g
  let D := (Real.sqrt (2*Real.pi) : ℂ)
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hu : ContDiff ℝ ∞ u := quadrupole_profile_smooth I hg hs
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hu'' := (contDiff_infty_iff_deriv.mp hu').2
  have hu0 : u 0 = 0 := by
    rw [show u 0 = g 0 from quadrupole_profile_zero I g, dipole_g_zero hs (fun h => hA.not_gt h.1)]
  have hR : u =ᶠ[𝓝 T] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hB] with r hr
    exact quadrupole_profile_right I hs hr.le
  have huT : u T = 0 := hR.eq_of_nhds
  have hu'T : deriv u T = 0 := hR.deriv_eq.trans (deriv_const _ _)
  have hu''T : deriv (deriv u) T = 0 := by
    rw [hR.deriv.deriv_eq, deriv_const', deriv_const]
  obtain ⟨hL₁,hL₂⟩ := quadrupole_tip_derivatives I hg.continuous hs
  dsimp only
  intro ξ
  have h₁ := cutConeLine_fourier_deriv hT (hu.of_le (by simp)) huT ξ
  have h₂ := cutConeLine_fourier_deriv hT (hu'.of_le (by simp)) hu'T ξ
  have h₃ := cutConeLine_fourier_deriv hT (hu''.of_le (by simp)) hu''T ξ
  rw [hu0] at h₁
  simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_add] at h₁
  have hL (ξ : ℝ) : transform1 (cutConeLine T u) ξ = transform1 (scalarQuadrupoleLine I g) ξ := rfl
  rw [hL] at h₁
  rw [show deriv u 0 = _ from hL₁, h₁] at h₂
  rw [show deriv (deriv u) 0 = _ from hL₂, h₂] at h₃
  push_cast at h₂ h₃
  constructor
  · rw [h₂]
    ring
  · intro hm
    rw [h₃, hm]
    push_cast
    ring

/-- The two derivative jumps determine the exact leading high-frequency
coefficients of the complete zero-extended quadrupole line. -/
theorem scalarQuadrupoleLine_tip_limits (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Tendsto (fun ξ : ℝ => (Complex.I * (ξ : ℂ))^2 * transform1 (scalarQuadrupoleLine I g) ξ)
        atTop (𝓝 ((6 * (scalarQuadrupoleTipMoment I g 2 : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ))) ∧
      (scalarQuadrupoleTipMoment I g 2 = 0 →
        Tendsto (fun ξ : ℝ => (Complex.I * (ξ : ℂ))^3 * transform1 (scalarQuadrupoleLine I g) ξ)
        atTop (𝓝 ((-24 * (scalarQuadrupoleTipMoment I g 3 : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ)))) := by
  let T := 2*I.center
  let u := scalarQuadrupoleRadialProfile T g
  have h := quadrupole_endpoint_cut_derivs I hg hs
  have hu := quadrupole_profile_smooth I hg hs
  have h₁ := (contDiff_infty_iff_deriv.mp hu).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have h₃ := (contDiff_infty_iff_deriv.mp h₂).2
  constructor
  · simp_rw [fun ξ => (h ξ).1]
    simpa only [add_zero] using tendsto_const_nhds.add
      (transform1_atTop_zero (cutConeLine_integrable T h₂.continuous).1)
  · intro hm
    simp_rw [fun ξ => (h ξ).2 hm]
    simpa only [add_zero] using tendsto_const_nhds.add
      (transform1_atTop_zero (cutConeLine_integrable T h₃.continuous).1)

private theorem quadrupole_radial_integrable_of_amplitude (H : Harmonics) (i : Fin 5)
    {R : ℝ → ℂ} (h : Amplitude (quadrupoleLift H i R)) :
    IntegrableOn (fun r => r^2 * ‖R r‖^2) (Ioi 0) := by
  let V (k : Space3) := ‖quadrupoleLift H i R k sc‖^2
  have hV : Integrable V := (memLp_two_iff_integrable_sq_norm (h.1 sc).aestronglyMeasurable).mp (h.1 sc)
  let e := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
  have he := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at he
  have hP : Integrable (fun p : Angle × Ioi (0 : ℝ) => V (p.2.val • p.1.val))
      (solid.prod (Measure.volumeIoiPow 2)) := by
    have hV' := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hV.integrableOn
    exact ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding
      (g := V ∘ Subtype.val)).mpr hV'
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hR : Integrable (fun r : Ioi (0 : ℝ) => ‖R r.val‖^2) (Measure.volumeIoiPow 2) := by
    apply hP.integral_prod_right.congr
    exact ae_of_all _ fun r => by
      change (∫ n : Angle, V (r.val • n.val) ∂solid) = ‖R r.val‖^2
      have he' (n : Angle) : V (r.val • n.val) =
          (H.atMode (scalarQuadrupoleMode i) n.val * H.atMode (scalarQuadrupoleMode i) n.val) * ‖R r.val‖^2 := by
        unfold V
        rw [quadrupoleLift_polar H i R n r.property, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, pow_two]
      simp_rw [he']
      simp [integral_mul_const, quadrupoleAngular_orthonormal]
  have hp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  unfold Measure.volumeIoiPow at hR
  have h' := (integrable_withDensity_iff_integrable_smul' hp
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hR
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  change Integrable (fun r : Ioi (0 : ℝ) => r.val^2 * ‖R r.val‖^2)
    ((volume : Measure ℝ).comap Subtype.val)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using h'

private theorem quadrupole_weight_limit_zero (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) (g : ℝ → ℝ) (m : ℕ) {C : ℂ}
    (hX : X m (toEnergy c (scalarQuadrupoleAmplitude c H I i g)))
    (hL : Tendsto (fun ξ : ℝ => (Complex.I * (ξ : ℂ))^(m+1) *
      transform1 (scalarQuadrupoleLine I g) ξ) atTop (𝓝 C)) : C = 0 := by
  by_contra hC
  let F := transform1 (scalarQuadrupoleLine I g)
  let K : ℝ := (‖C‖ / 2)^2 * 8 / ((2 : ℝ)^(m+1))^2
  have hP : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun r : ℝ => ‖(Complex.I * ((2*r : ℝ) : ℂ))^(m+1) * F (2*r)‖)
      atTop (𝓝 ‖C‖) :=
    (hL.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).2 tendsto_id)).norm
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (half_lt_self hP)))
  let S := max R 1
  have hS : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  unfold X at hX
  rw [weightedQuadrupoleRadial_eq] at hX
  have hI := (quadrupole_radial_integrable_of_amplitude H i hX).mono_set
    (show Ioi S ⊆ Ioi 0 from fun _ hr => hS.trans hr)
  have hConstant : IntegrableOn (fun _ : ℝ => K) (Ioi S) := by
    apply hI.mono' stronglyMeasurable_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hS.trans hr
    have hd : ‖C‖ / 2 < ‖(Complex.I * ((2*r : ℝ) : ℂ))^(m+1) * F (2*r)‖ :=
      hR r ((le_max_left R 1).trans hr.le)
    have hnorm : ‖Complex.I * ((2*r : ℝ) : ℂ)‖ = 2*r := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hD : (‖C‖ / 2)^2 ≤ ((2 * r)^(m+1))^2 * ‖F (2*r)‖^2 := by
      rw [norm_mul, norm_pow, hnorm] at hd
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : 0 ≤ ‖C‖ / 2) hd.le 2
    change ‖K‖ ≤ r^2 * ‖weightedDipoleRadial c I F m r‖^2
    rw [Real.norm_of_nonneg hK.le, weightedDipoleRadial_normSq c I F m hp]
    have hpow : (r^(m+1))^2 = r^2 * (r^2)^m := by
      rw [pow_succ' r m, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
    have hpowle : (r^2)^m ≤ (1+r^2)^m :=
      pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) m
    have htwo : 0 < ((2 : ℝ)^(m+1))^2 := by positivity
    calc
      K ≤ (((2*r)^(m+1))^2 * ‖F (2*r)‖^2) * 8 / ((2 : ℝ)^(m+1))^2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by norm_num)) htwo.le
      _ = r^2 * ((r^2)^m * (8 * ‖F (2*r)‖^2)) := by
        rw [mul_pow (2:ℝ) r, mul_pow, hpow]
        field_simp [htwo.ne']
      _ ≤ _ := by gcongr
  rcases (integrableOn_const_iff (C := K)).mp hConstant with h | h
  · exact hK.ne' (enorm_eq_zero.mp h)
  · rw [Real.volume_Ioi] at h
    exact (lt_irrefl _ h).elim

/-- The first extra energy weight forces the linear tip coefficient to vanish. -/
theorem scalarQuadrupole_tipMoment_two_zero_of_firstWeight (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hX : X 1 (toEnergy c (scalarQuadrupoleAmplitude c H I i g))) :
    scalarQuadrupoleTipMoment I g 2 = 0 := by
  have h := quadrupole_weight_limit_zero c H I i g 1 hX (scalarQuadrupoleLine_tip_limits I hg hs).1
  have hD : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hD)).resolve_left (by norm_num))

/-- With the first coefficient zero, the second extra energy weight forces
the quadratic tip coefficient to vanish as well. -/
theorem scalarQuadrupole_tipMoment_three_zero_of_secondWeight (c : Constants) (H : Harmonics)
    (I : Band) (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (h₂ : scalarQuadrupoleTipMoment I g 2 = 0)
    (hX : X 2 (toEnergy c (scalarQuadrupoleAmplitude c H I i g))) :
    scalarQuadrupoleTipMoment I g 3 = 0 := by
  have h := quadrupole_weight_limit_zero c H I i g 2 hX ((scalarQuadrupoleLine_tip_limits I hg hs).2 h₂)
  have hD : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hD)).resolve_left (by norm_num))

/-- Vanishing of both moments is sufficient for every canonical polynomial
weight of the physical energy amplitude. -/
theorem scalarQuadrupoleAmplitude_smoothEnergy_of_tipMoments_zero (c : Constants)
    (H : Harmonics) (I : Band) (i : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (h₂ : scalarQuadrupoleTipMoment I g 2 = 0) (h₃ : scalarQuadrupoleTipMoment I g 3 = 0) :
    SmoothEnergy (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) := by
  obtain ⟨hc, hK⟩ := scalarQuadrupoleLine_smoothCompact_of_tipMoments_zero hg hs h₂ h₃
  obtain ⟨F, hF⟩ := transform1_schwartz hc hK
  intro m
  unfold X
  rw [weightedQuadrupoleRadial_eq, ← hF]
  exact quadrupoleLift_amplitude H i (weightedDipoleRadial_measurable c I F.continuous.measurable m)
    (schwartz_dipole_radial c I F m)

private theorem quadrupole_smoothEnergy_inverse_iff {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    SmoothEnergy (toEnergy c (B.test (scalarQuadrupoleProfile i g))) ↔
      SmoothEnergy (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) := by
  have hEq := scalarQuadrupoleAmplitude_inverse_eq B i hg hs
  have he (m : ℕ) : xWeight m (toEnergy c (B.test (scalarQuadrupoleProfile i g))) =ᵐ[volume]
      xWeight m (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) :=
    hEq.mono fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  have hTransfer {F G : Amp} (hFG : F =ᵐ[volume] G) (hF : Amplitude F) : Amplitude G :=
    ⟨fun j => (hF.1 j).ae_eq (hFG.fun_comp fun v => v j),
      (hF.2.and hFG).mono fun k ⟨hk, heq⟩ => heq ▸ hk⟩
  exact ⟨fun h m => hTransfer (he m) (h m), fun h m => hTransfer (he m).symm (h m)⟩

/-- The frozen admission condition on each scalar quadrupole is exactly the
simultaneous vanishing of the inverse-square and inverse-cube tip moments. -/
theorem scalarQuadrupoleInverse_admitted_iff_tipMoments_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.Admitted (scalarQuadrupoleProfile i g) ↔
      scalarQuadrupoleTipMoment I g 2 = 0 ∧ scalarQuadrupoleTipMoment I g 3 = 0 := by
  have hY := smoothList_scalarQuadrupoleProfile i hg hs
  have hS := quadrupole_smoothEnergy_inverse_iff B i hg hs
  constructor
  · intro h
    have hA := hS.mp h.2
    have h₂ := scalarQuadrupole_tipMoment_two_zero_of_firstWeight c H I i hg hs (hA 1)
    exact ⟨h₂, scalarQuadrupole_tipMoment_three_zero_of_secondWeight c H I i hg hs h₂ (hA 2)⟩
  · rintro ⟨h₂,h₃⟩
    exact ⟨hY, hS.mpr (scalarQuadrupoleAmplitude_smoothEnergy_of_tipMoments_zero c H I i hg hs h₂ h₃)⟩

end QG.Scalar.Laboratory
