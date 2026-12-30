import QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

/-! The exact energy of the full-band scalar dipole at the original mark. -/

noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff ComplexConjugate FourierTransform Interval InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipole_compact_profile dipole_g_zero dipoleTail dipole_tail_deriv dipole_tail_smooth
  dipoleLineSmoothExtension dipole_line_extension_smooth dipole_line_extension_pos dipole_line_endpoint
  dipole_line_extension_right dipole_line_extension_deriv_right dipole_line_nonpos FourierRay_IBP
  full_integral_eq_interval weightedDipoleRadial weightedDipoleRadial_eq weightedDipoleRadial_normSq
  from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

open private transformShape_dipole from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private complexProfile LineL2 line_fourier_ae_eq_L2 line_fourier_integral_norm_sq real_fourier_conj
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private dipoleLift dipoleLift_pair from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction

private theorem dipole_div_continuous {I : Band} {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) : Continuous (fun r => g r / r) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : r = 0
  · subst r
    have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
    apply continuousAt_const.congr
    filter_upwards [Iio_mem_nhds hA] with r hr
    rw [dipole_g_zero hs (fun hm => hr.not_gt hm.1), zero_div]
  · exact hg.continuousAt.div continuousAt_id h

private theorem extension_first_derivative {I : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : 0 < r) :
    deriv (dipoleLineSmoothExtension I g) r =
      deriv g r + 2 * (g r / r - dipoleTail I g r) := by
  have hd := ((hg.differentiable (by simp) r).hasDerivAt.sub
    (((hasDerivAt_id' r).const_mul 2).mul (dipole_tail_deriv hg hs r))).deriv
  change deriv (dipoleLineSmoothExtension I g) r = _ at hd
  rw [hd]
  field_simp [hr.ne']
  ring

private theorem tail_radial_energy_identity (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in 0..T, (deriv (dipoleLineSmoothExtension I g) r)^2) =
      ∫ r in 0..T, (deriv g r)^2 + 2 * (g r / r)^2 := by
  let T := 2 * I.center
  let a := deriv g
  let b (r : ℝ) := g r / r
  let p := dipoleTail I g
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have g0 : g 0 = 0 := dipole_g_zero hs (fun hm => hA.not_ge hm.1.le)
  have gT : g T = 0 := dipole_g_zero hs (fun hm => hB.not_gt hm.2)
  have pT : p T = 0 := intervalIntegral.integral_same
  have ha : Continuous a := hg.continuous_deriv (by simp)
  have hb : Continuous b := dipole_div_continuous hg.continuous hs
  have hp : Continuous p := (dipole_tail_smooth hg hs).continuous
  have hga (r : ℝ) : HasDerivAt g (a r) r := (hg.differentiable (by simp) r).hasDerivAt
  have hpb (r : ℝ) : HasDerivAt p (-(g r / r^2)) r := dipole_tail_deriv hg hs r
  have hab : (∫ r in 0..T, 2 * (a r * b r) - (b r)^2) = 0 := by
    have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) :
        HasDerivAt (fun r => g r * b r) (2 * (a r * b r) - (b r)^2) r := by
      have hd := (hga r).mul ((hga r).div (hasDerivAt_id' r) hr.1.ne')
      refine hd.congr_deriv ?_
      dsimp only [b, Pi.div_apply, Pi.pow_apply]
      field_simp [hr.1.ne']
      ring
    have hi : IntervalIntegrable (fun r => 2 * (a r * b r) - (b r)^2) volume 0 T :=
      ((continuous_const.mul (ha.mul hb)).sub (hb.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hg.continuous.mul hb).continuousOn hD hi]
    simp only [Pi.mul_apply, g0, gT, zero_mul, sub_self]
  have hap : (∫ r in 0..T, a r * p r - (b r)^2) = 0 := by
    have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) :
        HasDerivAt (fun r => g r * p r) (a r * p r - (b r)^2) r := by
      refine ((hga r).mul (hpb r)).congr_deriv ?_
      dsimp only [b, Pi.div_apply, Pi.pow_apply]
      field_simp [hr.1.ne']
      ring
    have hi : IntervalIntegrable (fun r => a r * p r - (b r)^2) volume 0 T :=
      ((ha.mul hp).sub (hb.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hg.continuous.mul hp).continuousOn hD hi]
    simp only [Pi.mul_apply, g0, gT, zero_mul, sub_self]
  have hbp : (∫ r in 0..T, (p r)^2 - 2 * (b r * p r)) = 0 := by
    have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) T) :
        HasDerivAt (fun r => r * (p r)^2) ((p r)^2 - 2 * (b r * p r)) r := by
      refine ((hasDerivAt_id' r).mul ((hpb r).pow 2)).congr_deriv ?_
      dsimp only [b, Pi.div_apply, Pi.pow_apply]
      field_simp [hr.1.ne']
      ring
    have hi : IntervalIntegrable (fun r => (p r)^2 - 2 * (b r * p r)) volume 0 T :=
      ((hp.pow 2).sub (continuous_const.mul (hb.mul hp))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (continuous_id.mul (hp.pow 2)).continuousOn hD hi]
    simp [pT]
  change (∫ r in 0..T, (deriv (dipoleLineSmoothExtension I g) r)^2) =
    ∫ r in 0..T, (a r)^2 + 2 * (b r)^2
  have he :
      (∫ r in 0..T, (deriv (dipoleLineSmoothExtension I g) r)^2) =
        ∫ r in 0..T, ((a r)^2 + 2 * (b r)^2) +
          (2 * (2 * (a r * b r) - (b r)^2) - 4 * (a r * p r - (b r)^2) +
            4 * ((p r)^2 - 2 * (b r * p r))) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    dsimp only
    rw [extension_first_derivative hg hs hr.1]
    dsimp [a, b, p]
    ring
  have hc1 : Continuous (fun r => (a r)^2 + 2 * (b r)^2) :=
    (ha.pow 2).add (continuous_const.mul (hb.pow 2))
  have hc2 : Continuous (fun r => 2 * (a r * b r) - (b r)^2) :=
    (continuous_const.mul (ha.mul hb)).sub (hb.pow 2)
  have hc3 : Continuous (fun r => a r * p r - (b r)^2) := (ha.mul hp).sub (hb.pow 2)
  have hc4 : Continuous (fun r => (p r)^2 - 2 * (b r * p r)) :=
    (hp.pow 2).sub (continuous_const.mul (hb.mul hp))
  have h2 := (hc2.intervalIntegrable (μ := volume) 0 T).const_mul (2 : ℝ)
  have h3 := (hc3.intervalIntegrable (μ := volume) 0 T).const_mul (4 : ℝ)
  have h4 := (hc4.intervalIntegrable (μ := volume) 0 T).const_mul (4 : ℝ)
  rw [he, intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) ((h2.sub h3).add h4),
    intervalIntegral.integral_add (h2.sub h3) h4, intervalIntegral.integral_sub h2 h3]
  simp only [intervalIntegral.integral_const_mul, hab, hap, hbp, mul_zero, sub_zero, add_zero]

private def dipoleLineFirst (I : Band) (g : ℝ → ℝ) : ℝ → ℝ :=
  (Ioc 0 (2*I.center)).indicator (deriv (dipoleLineSmoothExtension I g))

private theorem dipoleLineFirst_integrable (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) :
    Integrable (dipoleLineFirst I g) ∧ MemLp (dipoleLineFirst I g) 2 volume := by
  let T := 2 * I.center
  let v := deriv (dipoleLineSmoothExtension I g)
  have hc : Continuous v := (contDiff_infty_iff_deriv.mp (dipole_line_extension_smooth hg hs)).2.continuous
  have hi : IntegrableOn v (Ioc 0 T) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r => ‖v r‖^2) (Ioc 0 T) :=
    ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  change Integrable ((Ioc 0 T).indicator v) ∧ MemLp ((Ioc 0 T).indicator v) 2 volume
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 hi, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm
    (hc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable).2
  have he (r : ℝ) : ‖(Ioc 0 T).indicator v r‖^2 = (Ioc 0 T).indicator (fun x => ‖v x‖^2) r := by
    by_cases hr : r ∈ Ioc 0 T <;> simp [hr]
  simp_rw [he]
  exact (integrable_indicator_iff measurableSet_Ioc).2 h2

private theorem dipoleLineFirst_sq_integral (I : Band) (g : ℝ → ℝ) :
    (∫ r, (dipoleLineFirst I g r)^2) =
      ∫ r in 0..(2*I.center), (deriv (dipoleLineSmoothExtension I g) r)^2 := by
  let T := 2 * I.center
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have he : (fun r => (dipoleLineFirst I g r)^2) =
      (Ioc 0 T).indicator (fun r => (deriv (dipoleLineSmoothExtension I g) r)^2) := by
    funext r
    by_cases hr : r ∈ Ioc 0 T
    · simp [dipoleLineFirst, show r ∈ Ioc 0 (2*I.center) from hr, hr]
    · simp [dipoleLineFirst, show r ∉ Ioc 0 (2*I.center) from hr, hr]
  rw [he, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hT]

/-- Fourier differentiation for the zero-extended dipole line. The only new
endpoint in the first integration by parts has value zero, even when the
right derivative there is nonzero. -/
private theorem dipoleLineFirst_fourier (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) (ξ : ℝ) :
    transform1 (dipoleLineFirst I g) ξ =
      (Complex.I * (ξ : ℂ)) * transform1 (dipoleLine g) ξ := by
  let T := 2 * I.center
  let u := dipoleLineSmoothExtension I g
  let E (r : ℝ) := cis (-ξ*r)
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hu1 : ContDiff ℝ 1 u := (dipole_line_extension_smooth hg hs).of_le (by simp)
  have huT : u T = 0 := dipole_line_extension_right hs hB.le
  have hu0 : u 0 = 0 := by
    change dipoleLineSmoothExtension I g 0 = 0
    rw [dipole_line_endpoint hs hA.le, mul_zero, zero_mul]
  have h1 : (∫ r, E r * (dipoleLineFirst I g r : ℂ)) =
      ∫ r in 0..T, E r * ((deriv u r : ℝ) : ℂ) := by
    rw [full_integral_eq_interval hT]
    · rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      simp only [dipoleLineFirst, indicator_of_mem (show r ∈ Ioc 0 (2*I.center) from hr), u]
    · intro r hr
      simp [dipoleLineFirst, show r ∉ Ioc 0 (2*I.center) from hr]
  have h2 : (∫ r, E r * (dipoleLine g r : ℂ)) = ∫ r in 0..T, E r * (u r : ℂ) := by
    rw [full_integral_eq_interval hT]
    · rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [dipole_line_extension_pos hs hr.1]
    · intro r hr
      have hz : dipoleLine g r = 0 := by
        by_cases hr0 : 0 < r
        · have hrT : T < r := lt_of_not_ge fun h => hr ⟨hr0, h⟩
          rw [dipole_line_extension_pos hs hr0, dipole_line_extension_right hs (hB.trans hrT).le]
        · exact dipole_line_nonpos hs (le_of_not_gt hr0)
      simp [hz]
  have hi := dipoleLine_integrable hg.continuous
    (hg.continuous.integrable_of_hasCompactSupport (dipole_compact_profile hs))
  rw [transform1_of_integrable (dipoleLineFirst_integrable I hg hs).1, transform1_of_integrable hi]
  change ((∫ r, E r * (dipoleLineFirst I g r : ℂ)) / _) =
    _ * ((∫ r, E r * (dipoleLine g r : ℂ)) / _)
  rw [h1, h2, FourierRay_IBP hu1 huT, hu0]
  simp only [Complex.ofReal_zero, neg_zero, zero_add, mul_div_assoc, E]

private theorem transform1_half_plancherel {f : ℝ → ℝ} (hf : Integrable f)
    (hf2 : MemLp f 2 volume) :
    (∫ ξ in Ioi (0 : ℝ), ‖transform1 f ξ‖^2) = (∫ r, (f r)^2) / 2 := by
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
  have hP : (∫ k, V k) = ∫ r, (f r)^2 := by
    rw [integral_congr_ae ha, line_fourier_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hf2c.coeFn_toLp] with r hr
    change U r = _ at hr
    rw [hr, complexProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hEven : Function.Even V := by
    intro k
    simp only [V, real_fourier_conj f hf, Complex.norm_conj]
  have hHalf : (∫ k, V k) = 2 * ∫ k in Ioi (0 : ℝ), V k := by
    rw [← integral_add_compl measurableSet_Ioi hV, compl_Ioi, ← integral_comp_neg_Ioi, neg_zero]
    simp_rw [show (fun k => V (-k)) = V from funext hEven]
    ring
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
  have hScale : (∫ k in Ioi (0 : ℝ), V k) =
      ∫ ξ in Ioi (0 : ℝ), ‖transform1 f ξ‖^2 := by
    simp_rw [hV']
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun ξ => ‖transform1 f ξ‖^2) 0 hq,
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  rw [hHalf, hScale] at hP
  linarith

private theorem physical_dipole_energy_fourier (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (scalarDipoleAmplitude c H I i g))^2 =
      ∫ ξ in Ioi (0 : ℝ), ξ^2 * ‖transform1 (dipoleLine g) ξ‖^2 := by
  let F := transform1 (dipoleLine g)
  let R := weightedDipoleRadial c I F 0
  have he : toEnergy c (scalarDipoleAmplitude c H I i g) = dipoleLift H i R := by
    rw [← weightedDipoleRadial_eq c H I i g 0]
    funext k
    simp [xWeight, weightedAmp]
  have hA := scalarDipoleAmplitude_finiteEnergy c H I i hg (dipole_compact_profile hs)
  rw [he] at hA ⊢
  have hP := dipoleLift_pair H i i R R hA hA
  simp only [ite_true, one_mul] at hP
  have hQ (r : ℝ) : (r : ℂ)^2 * (conj (R r) * R r) = ((r^2 * ‖R r‖^2 : ℝ) : ℂ) := by
    rw [mul_comm (conj (R r)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  have hP' : pairAmp (dipoleLift H i R) (dipoleLift H i R) =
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

private theorem dipole_modeEnergy_radial (I : Band) (i : Fin 3) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) :
    flatCone_modeEnergy (transformShape (scalarDipoleProfile i g)) (scalarDipoleMode i) =
      (∫ r in 0..(2*I.center), (deriv g r)^2 + 2 * (g r / r)^2) / 2 := by
  classical
  let T := 2 * I.center
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  rw [transformShape_dipole, flatCone_modeEnergy]
  simp only [scalarDipoleProfile, ite_true, show angular (scalarDipoleMode i) = 2 by
    norm_num [angular, scalarDipoleMode] ]
  rw [intervalIntegral.integral_of_le hT]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hr => hr.1)
  intro r hr
  have hrT : T < r := lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
  have h0 : r ∉ tsupport g := fun h => (hB.trans hrT).not_gt (hs h).2
  simp [image_eq_zero_of_notMem_tsupport h0, deriv_of_notMem_tsupport h0]

/-- The squared first-energy norm is exactly the frozen characteristic energy
of the physical scalar dipole. The full positive ray contributes, including
the derivative of the linear segment below the original band. -/
theorem scalarDipoleAmplitude_modeEnergy_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (scalarDipoleAmplitude c H I i g))^2 =
      flatCone_modeEnergy (transformShape (scalarDipoleProfile i g)) (scalarDipoleMode i) := by
  have hM (ξ : ℝ) : ξ^2 * ‖transform1 (dipoleLine g) ξ‖^2 =
      ‖transform1 (dipoleLineFirst I g) ξ‖^2 := by
    rw [dipoleLineFirst_fourier I hg hs, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  obtain ⟨hD, hD₂⟩ := dipoleLineFirst_integrable I hg hs
  rw [physical_dipole_energy_fourier c H I i hg hs]
  simp_rw [hM]
  rw [transform1_half_plancherel hD hD₂, dipoleLineFirst_sq_integral,
    tail_radial_energy_identity I hg hs, dipole_modeEnergy_radial I i hs]

/-- The scalar dipole supplies the frozen mode-energy estimate with constant
one, independently of the higher smooth-energy admission condition. -/
theorem scalarDipoleAmplitude_modeEnergy (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (scalarDipoleAmplitude c H I i g))^2 ≤
      flatCone_modeEnergy (transformShape (scalarDipoleProfile i g)) (scalarDipoleMode i) :=
  (scalarDipoleAmplitude_modeEnergy_eq c H I i hg hs).le

/-- The same energy equality for a dipole entry of a general smooth band
profile. This has the input order of the frozen marked-mode inverse. -/
theorem scalarDipoleAmplitude_profileModeEnergy_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {Y : Profile} (hY : smoothList Y I.range) :
    normAmp (toEnergy c (scalarDipoleAmplitude c H I i (transformShape Y (scalarDipoleMode i))))^2 =
      flatCone_modeEnergy (transformShape Y) (scalarDipoleMode i) := by
  classical
  let j := scalarDipoleMode i
  have hg : ContDiff ℝ ∞ (Y j) := contDiff_infty.mpr (hY.2.1 j)
  obtain ⟨K, _, hKI, hK⟩ := hY.1
  have hs : tsupport (Y j) ⊆ I.range := (hK j).trans hKI
  have ht : transformShape Y j = Y j := by simp [j, transformShape, scalarDipoleMode]
  change normAmp (toEnergy c (scalarDipoleAmplitude c H I i (transformShape Y j)))^2 = _
  rw [ht, scalarDipoleAmplitude_modeEnergy_eq c H I i hg hs, transformShape_dipole]
  simp only [j, flatCone_modeEnergy, scalarDipoleProfile, ite_true] at ht ⊢
  rw [ht]

end QG.Scalar.Laboratory
