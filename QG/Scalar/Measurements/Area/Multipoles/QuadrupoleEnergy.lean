import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleInverse
import QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy

/-! Exact first-energy norm of every scalar degree-two mode. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate Interval FourierTransform

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipole_g_zero FourierRay_IBP weightedDipoleRadial
  weightedDipoleRadial_normSq weightedDipoleRadial_measurable
  from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private transform1_half_plancherel from QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy
open private transformShape_quadrupole from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleInverse
open private quadrupoleLift quadrupoleLift_scalar quadrupoleLift_amplitude quadrupoleLift_pair
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAmplitude

private theorem quadrupole_tail_smooth (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) (n : ℕ) :
    ContDiff ℝ ∞ (fun r => ∫ t in r..(2*I.center), g t / t^n) := by
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hG : ContDiff ℝ ∞ (fun t => g t / t^n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hA] with r hr
      rw [dipole_g_zero hs (fun h => hr.not_gt h.1), zero_div]
    · exact hg.contDiffAt.div ((contDiff_id.pow n).contDiffAt) (pow_ne_zero _ ht)
  have hd (r : ℝ) : HasDerivAt (fun u => ∫ t in u..(2*I.center), g t / t^n)
      (-(g r / r^n)) r :=
    intervalIntegral.integral_hasDerivAt_left (hG.continuous.intervalIntegrable _ _)
      hG.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt, ?_⟩
  rw [show deriv (fun r => ∫ t in r..(2*I.center), g t / t^n) =
    (fun r => -(g r / r^n)) from funext fun r => (hd r).deriv]
  exact hG.neg

private theorem quadrupole_profile_smooth (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : ContDiff ℝ ∞ (scalarQuadrupoleRadialProfile (2*I.center) g) := by
  unfold scalarQuadrupoleRadialProfile
  have h₂ := quadrupole_tail_smooth I hg hs 2
  have h₃ := quadrupole_tail_smooth I hg hs 3
  fun_prop

private theorem quadrupole_profile_right (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : I.B ≤ r) :
    scalarQuadrupoleRadialProfile (2*I.center) g r = 0 := by
  have hB : I.B < 2 * I.center := by unfold Band.B; linarith [I.inside.2]
  have hTail (n : ℕ) : (∫ t in r..(2*I.center), g t / t^n) = 0 := by
    calc
      _ = ∫ t in r..(2*I.center), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have hbt := (le_min hr hB.le).trans ht.1
        change g t / t^n = 0
        rw [dipole_g_zero hs (fun h => h.2.not_ge hbt), zero_div]
      _ = _ := by simp
  unfold scalarQuadrupoleRadialProfile
  rw [dipole_g_zero hs (fun h => h.2.not_ge hr), hTail 2, hTail 3]
  ring

private theorem quadrupole_profile_zero (I : Band) (g : ℝ → ℝ) :
    scalarQuadrupoleRadialProfile (2*I.center) g 0 = g 0 := by
  simp [scalarQuadrupoleRadialProfile]

private def cutConeLine (T : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 T).indicator u

private theorem cutConeLine_integrable (T : ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    Integrable (cutConeLine T u) ∧ MemLp (cutConeLine T u) 2 volume := by
  have hi : IntegrableOn u (Ioc 0 T) :=
    (hu.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r => ‖u r‖^2) (Ioc 0 T) :=
    ((hu.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 hi, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm
    (hu.measurable.indicator measurableSet_Ioc).aestronglyMeasurable).2
  change Integrable (fun r => ‖cutConeLine T u r‖^2)
  have he (r : ℝ) : ‖cutConeLine T u r‖^2 = (Ioc 0 T).indicator (fun x => ‖u x‖^2) r := by
    by_cases hr : r ∈ Ioc 0 T <;> simp [cutConeLine, hr]
  simp_rw [he]
  exact (integrable_indicator_iff measurableSet_Ioc).2 h2

private theorem cutConeLine_sq_integral {T : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ) :
    (∫ r, (cutConeLine T u r)^2) = ∫ r in 0..T, (u r)^2 := by
  have he : (fun r => (cutConeLine T u r)^2) = (Ioc 0 T).indicator (fun r => (u r)^2) := by
    funext r
    by_cases hr : r ∈ Ioc 0 T <;> simp [cutConeLine, hr]
  rw [he, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hT]

private theorem cutConeLine_fourier_deriv {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (huT : u T = 0) (ξ : ℝ) :
    transform1 (cutConeLine T (deriv u)) ξ =
      -((u 0 : ℝ) : ℂ) / (Real.sqrt (2*Real.pi) : ℂ) +
        (Complex.I * (ξ : ℂ)) * transform1 (cutConeLine T u) ξ := by
  let E (r : ℝ) := cis (-ξ*r)
  have hcut {v : ℝ → ℝ} : (∫ r, E r * (cutConeLine T v r : ℂ)) =
      ∫ r in 0..T, E r * (v r : ℂ) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioc 0 T <;> simp [cutConeLine, hr]
  rw [transform1_of_integrable (cutConeLine_integrable T (hu.continuous_deriv (by decide))).1,
    transform1_of_integrable (cutConeLine_integrable T hu.continuous).1]
  change ((∫ r, E r * (cutConeLine T (deriv u) r : ℂ)) / _) =
    _ + _ * ((∫ r, E r * (cutConeLine T u r : ℂ)) / _)
  rw [hcut, hcut, FourierRay_IBP hu huT ξ, add_div, mul_div_assoc]

private theorem weightedQuadrupoleRadial_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) (g : ℝ → ℝ) (m : ℕ) :
    xWeight m (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) =
      quadrupoleLift H i (weightedDipoleRadial c I (transform1 (scalarQuadrupoleLine I g)) m) := by
  unfold scalarQuadrupoleAmplitude
  funext k a
  rcases a with ⟨u,v⟩ | a
  · simp [xWeight, toEnergy, weightedAmp, quadrupoleLift]
  · cases a
    change xWeight m (toEnergy c (quadrupoleLift H i _)) k sc =
      quadrupoleLift H i _ k sc
    simp only [xWeight, toEnergy, weightedAmp, Pi.smul_apply, quadrupoleLift_scalar,
      weightedDipoleRadial, bracket, Complex.real_smul]
    ring

private theorem physical_quadrupole_energy_fourier (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) (g : ℝ → ℝ)
    (hI : IntegrableOn (fun ξ : ℝ => ξ^2 * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2) (Ioi 0))
    (hM : Measurable (transform1 (scalarQuadrupoleLine I g))) :
    Amplitude (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) ∧
      normAmp (toEnergy c (scalarQuadrupoleAmplitude c H I i g))^2 =
      ∫ ξ in Ioi (0 : ℝ), ξ^2 * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2 := by
  let F := transform1 (scalarQuadrupoleLine I g)
  let R := weightedDipoleRadial c I F 0
  have he : toEnergy c (scalarQuadrupoleAmplitude c H I i g) = quadrupoleLift H i R := by
    rw [← weightedQuadrupoleRadial_eq c H I i g 0]
    funext k
    simp [xWeight, weightedAmp]
  have hA : Amplitude (quadrupoleLift H i R) := by
    apply quadrupoleLift_amplitude H i (weightedDipoleRadial_measurable c I hM 0)
    have hScale := (integrableOn_Ioi_comp_mul_left_iff
      (fun ξ : ℝ => ξ^2 * ‖F ξ‖^2) 0 (by norm_num : (0 : ℝ) < 2)).2
      (by simpa only [mul_zero] using hI)
    refine (hScale.const_mul (2 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 2 * ((2*r)^2 * ‖F (2*r)‖^2) = r^2 * ‖weightedDipoleRadial c I F 0 r‖^2
    rw [weightedDipoleRadial_normSq c I F 0 hr, pow_zero, one_mul]
    ring
  rw [he]
  refine ⟨hA, ?_⟩
  have hP := quadrupoleLift_pair H i i R R hA hA
  simp only [ite_true, one_mul] at hP
  have hQ (r : ℝ) : (r : ℂ)^2 * (conj (R r) * R r) = ((r^2 * ‖R r‖^2 : ℝ) : ℂ) := by
    rw [mul_comm (conj (R r)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  have hP' : pairAmp (quadrupoleLift H i R) (quadrupoleLift H i R) =
      ((∫ r in Ioi (0 : ℝ), r^2 * ‖R r‖^2 : ℝ) : ℂ) := by
    apply hP.trans
    simp_rw [hQ]
    exact integral_ofReal (𝕜 := ℂ) (f := fun r => r^2 * ‖R r‖^2)
  rw [normAmp, hP', Complex.ofReal_re, Real.sq_sqrt (integral_nonneg (fun _ => by positivity))]
  have hR (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^2 * ‖R r‖^2 = 2 * ((2*r)^2 * ‖F (2*r)‖^2) := by
    change r^2 * ‖weightedDipoleRadial c I F 0 r‖^2 = _
    rw [weightedDipoleRadial_normSq c I F 0 hr, pow_zero, one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hR, integral_const_mul,
    integral_comp_mul_left_Ioi (fun ξ => ξ^2 * ‖F ξ‖^2) 0 (by norm_num : 0 < (2 : ℝ)),
    mul_zero, smul_eq_mul, ← mul_assoc]
  norm_num [F]

private theorem quadrupole_modeEnergy_radial (I : Band) (i : Fin 5) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) :
    flatCone_modeEnergy (transformShape (scalarQuadrupoleProfile i g)) (scalarQuadrupoleMode i) =
      (∫ r in 0..(2*I.center), (deriv g r)^2 + 6 * (g r / r)^2) / 2 := by
  classical
  let T := 2 * I.center
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  rw [transformShape_quadrupole, flatCone_modeEnergy]
  simp only [scalarQuadrupoleProfile, ite_true, show angular (scalarQuadrupoleMode i) = 6 by
    norm_num [angular, scalarQuadrupoleMode] ]
  rw [intervalIntegral.integral_of_le hT]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hr => hr.1)
  intro r hr
  have hrT : T < r := lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
  have h0 : r ∉ tsupport g := fun h => (hB.trans hrT).not_gt (hs h).2
  simp [image_eq_zero_of_notMem_tsupport h0, deriv_of_notMem_tsupport h0]

open private complexProfile LineL2 line_fourier_ae_eq_L2 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem transform1_sq_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : MemLp f 2 volume) : Integrable (fun ξ => ‖transform1 f ξ‖^2) := by
  let q : ℝ := 2 * Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  have hfc : Integrable (complexProfile f) := Complex.ofRealCLM.integrable_comp hf
  have hf2c : MemLp (complexProfile f) 2 volume := Complex.ofRealCLM.comp_memLp' hf2
  let U : LineL2 := hf2c.toLp (complexProfile f)
  let V (k : ℝ) := ‖(𝓕 (complexProfile f)) k‖^2
  have he := line_fourier_ae_eq_L2 hfc hf2c
  have ha : V =ᵐ[volume] fun k => ‖(𝓕 U : LineL2) k‖^2 := by
    filter_upwards [he] with k hk
    simp only [V, U, hk]
  have hV : Integrable V :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (𝓕 U : LineL2)).aestronglyMeasurable).mp
      (Lp.memLp (𝓕 U : LineL2))).congr ha.symm
  have hFour (k : ℝ) : (𝓕 (complexProfile f)) k =
      (Real.sqrt q : ℂ) * transform1 f (q*k) := by
    rw [Real.fourier_real_eq_integral_exp_smul, transform1_of_integrable hf,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hq).ne')]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      have hph : -2 * Real.pi * r * k = -(q*k)*r := by dsimp [q]; ring
      simp only [hph, cis, complexProfile, smul_eq_mul, mul_comm Complex.I]
  have hV' (k : ℝ) : V k = q * ‖transform1 f (q*k)‖^2 := by
    change ‖(𝓕 (complexProfile f)) k‖^2 = _
    rw [hFour, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq.le]
  have hI : Integrable (fun k : ℝ => ‖transform1 f (q*k)‖^2) := by
    apply (hV.const_mul q⁻¹).congr
    exact ae_of_all _ fun k => by
      change q⁻¹ * V k = _
      rw [hV', ← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
  exact (integrable_comp_mul_left_iff (fun ξ => ‖transform1 f ξ‖^2) hq.ne').1 hI

/-- Exact first-energy norm at the same mark and for each of the five
quadrupole rows, without either tip moment condition. -/
theorem scalarQuadrupoleAmplitude_firstEnergy (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Amplitude (toEnergy c (scalarQuadrupoleAmplitude c H I i g)) ∧
      normAmp (toEnergy c (scalarQuadrupoleAmplitude c H I i g))^2 =
      flatCone_modeEnergy (transformShape (scalarQuadrupoleProfile i g)) (scalarQuadrupoleMode i) := by
  let T := 2*I.center
  let u := scalarQuadrupoleRadialProfile T g
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hu : ContDiff ℝ ∞ u := quadrupole_profile_smooth I hg hs
  have hu0 : u 0 = 0 := by
    rw [show u 0 = g 0 from quadrupole_profile_zero I g, dipole_g_zero hs (fun h => hA.not_gt h.1)]
  have huT : u T = 0 := quadrupole_profile_right I hs hB.le
  have hF (ξ : ℝ) : ξ^2 * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2 =
      ‖transform1 (cutConeLine T (deriv u)) ξ‖^2 := by
    rw [cutConeLine_fourier_deriv hT (hu.of_le (by simp)) huT, hu0]
    simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_add, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  obtain ⟨h1, h2⟩ := cutConeLine_integrable T
    ((contDiff_infty_iff_deriv.mp hu).2.continuous)
  have hInt : IntegrableOn (fun ξ : ℝ => ξ^2 * ‖transform1 (scalarQuadrupoleLine I g) ξ‖^2) (Ioi 0) := by
    simp_rw [hF]
    exact (transform1_sq_integrable h1 h2).integrableOn
  have hm := (transform1_of_integrable_continuous (scalarQuadrupoleLine_integrable I hg hs)).measurable
  obtain ⟨hA, hE⟩ := physical_quadrupole_energy_fourier c H I i g hInt hm
  refine ⟨hA, ?_⟩
  rw [hE]
  simp_rw [hF]
  rw [transform1_half_plancherel h1 h2, cutConeLine_sq_integral hT,
    scalarQuadrupoleRadialProfile_energy I (hg.of_le (by simp)) hs, quadrupole_modeEnergy_radial I i hs]

/-- Exact squared first-energy norm of the frozen inverse on one scalar
quadrupole, including the exterior and tip contributions of its line. -/
theorem scalarQuadrupoleInverse_modeEnergy_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (B.test (scalarQuadrupoleProfile i g)))^2 =
      flatCone_modeEnergy (transformShape (scalarQuadrupoleProfile i g)) (scalarQuadrupoleMode i) := by
  let U := toEnergy c (B.test (scalarQuadrupoleProfile i g))
  let V := toEnergy c (scalarQuadrupoleAmplitude c H I i g)
  have he : pairAmp U U = pairAmp V V := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [scalarQuadrupoleAmplitude_inverse_eq B i hg hs] with k hk
    simp only [U, V, toEnergy, weightedAmp, hk]
  calc
    _ = normAmp V ^ 2 := by change normAmp U ^ 2 = _; rw [normAmp, normAmp, he]
    _ = _ := (scalarQuadrupoleAmplitude_firstEnergy c H I i hg hs).2

end QG.Scalar.Laboratory
