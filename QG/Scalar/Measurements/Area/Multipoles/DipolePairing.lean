import QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction

/-! The normalized scalar dipole amplitude realizes the signed flux on the
full positive cone ray against each matched annular test. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate Interval

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipole_mark_characteristic_eq fourierFactor annularScalar from QG.Scalar.Measurements.Area.Modular.AreaFlux

private theorem mul_cis (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis
  rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

private theorem conj_cis (a : ℝ) : conj (cis a) = cis (-a) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem compact_profile {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range) :
    HasCompactSupport g :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g) (hs.trans Ioo_subset_Icc_self)

private theorem profile_zero {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range)
    {r : ℝ} (hr : r ∉ I.range) : g r = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))

private theorem profile_div_sq_continuous {I : Band} {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) : Continuous (fun r => g r / r^2) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : r = 0
  · subst r
    have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
    apply continuousAt_const.congr
    filter_upwards [Iio_mem_nhds hA] with t ht
    have hz := profile_zero hs (show t ∉ I.range from fun hm => not_lt_of_ge ht.le hm.1)
    rw [hz, zero_div]
  · exact hg.continuousAt.div ((continuous_id.pow 2).continuousAt) (pow_ne_zero _ h)

private theorem positive_fourier_integral {g : ℝ → ℝ} (hg : Integrable g) (q : ℝ) :
    (∫ r, cis (2*q*r) * (g r : ℂ)) =
      (Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 g (2*q)) := by
  let F (r : ℝ) : ℂ := cis (-(2*q)*r) * (g r : ℂ)
  have hI := integral_conj (μ := volume) (f := F)
  change (∫ r, conj (F r)) = conj (∫ r, F r) at hI
  have hp : ∀ r, conj (F r) = cis (2*q*r) * (g r : ℂ) := by
    intro r
    simp only [F, map_mul, conj_cis, Complex.conj_ofReal, neg_mul, neg_neg]
  simp_rw [hp] at hI
  rw [hI, transform1_of_integrable hg]
  change conj (∫ r, F r) = _ * conj ((∫ r, F r) / _)
  rw [map_div₀, Complex.conj_ofReal, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- The primitive of the outgoing exponential times radius, starting at zero.
The subtractand `1` is the fixed endpoint after extracting the mark phase. -/
private def rayPrimitive (q r : ℝ) : ℂ :=
  let j := 2 * Complex.I * (q : ℂ)
  ((r : ℂ) * cis (2*q*r) - (cis (2*q*r) - 1) / j) / j

private theorem rayPrimitive_zero (q : ℝ) : rayPrimitive q 0 = 0 := by
  simp [rayPrimitive, cis]

private theorem rayPrimitive_deriv {q : ℝ} (hq : q ≠ 0) (r : ℝ) :
    HasDerivAt (rayPrimitive q) ((r : ℂ) * cis (2*q*r)) r := by
  let j := 2 * Complex.I * (q : ℂ)
  have hj : j ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hq)
  have he : HasDerivAt (fun t : ℝ => cis (2*q*t)) (j * cis (2*q*r)) r := by
    simpa only [j, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_left_comm, mul_assoc] using
      QG.Scalar.Barriers.hasDerivAt_cis (2*q) r
  have hh := (((hasDerivAt_id' r).ofReal_comp.mul he).sub ((he.sub_const 1).div_const j)).div_const j
  refine hh.congr_deriv ?_
  simp only [Complex.ofReal_one]
  field_simp [hj]
  ring

/-- Integration by parts moves the cone primitive onto the upper tail of the
profile. Its two boundary products vanish since the primitive is zero at the
tip and the profile's upper tail is zero at the rim. -/
private theorem dipole_ray_integral {I : Band} {g : ℝ → ℝ} (hg : Continuous g)
    (hs : tsupport g ⊆ I.range) {q : ℝ} (hq : q ≠ 0) :
    let T := 2*I.center
    (∫ r in 0..T, cis (2*q*r) * (g r : ℂ) -
      2 * ((g r / r^2 : ℝ) : ℂ) * rayPrimitive q r) =
      ∫ r, cis (2*q*r) * (dipoleLine g r : ℂ) := by
  let T := 2*I.center
  let e (r : ℝ) := cis (2*q*r)
  let h (r : ℝ) : ℝ := g r / r^2
  let P (r : ℝ) : ℂ := ∫ x in r..T, (h x : ℂ)
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hhc : Continuous (fun r => (h r : ℂ)) :=
    Complex.continuous_ofReal.comp (profile_div_sq_continuous hg hs)
  have hPc (r : ℝ) : HasDerivAt P (-(h r : ℂ)) r :=
    intervalIntegral.integral_hasDerivAt_left (hhc.intervalIntegrable r T)
      hhc.stronglyMeasurable.stronglyMeasurableAtFilter hhc.continuousAt
  have hec : Continuous e := by unfold e cis; fun_prop
  have hrec : Continuous (fun r : ℝ => (r : ℂ) * e r) := Complex.continuous_ofReal.mul hec
  have hPc' : Continuous P := continuous_iff_continuousAt.mpr fun r => (hPc r).continuousAt
  have hJc : Continuous (rayPrimitive q) :=
    continuous_iff_continuousAt.mpr fun r => (rayPrimitive_deriv hq r).continuousAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hPc'.continuousOn hJc.continuousOn (fun r _ => hPc r)
    (fun r _ => rayPrimitive_deriv hq r) (hhc.neg.intervalIntegrable 0 T)
    (hrec.intervalIntegrable 0 T)
  have hPT : P T = 0 := intervalIntegral.integral_same
  simp only [hPT, zero_mul, rayPrimitive_zero, mul_zero, sub_self, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_neg] at hIBP
  have h1 : IntervalIntegrable (fun r => e r * (g r : ℂ)) volume 0 T :=
    (hec.mul (Complex.continuous_ofReal.comp hg)).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun r => (h r : ℂ) * rayPrimitive q r) volume 0 T :=
    (hhc.mul hJc).intervalIntegrable 0 T
  have h3 : IntervalIntegrable (fun r => P r * ((r : ℂ) * e r)) volume 0 T :=
    (hPc'.mul hrec).intervalIntegrable 0 T
  have hout : ∀ r > T, g r = 0 := fun r hr =>
    profile_zero hs (fun hm => (hB.trans hr).not_gt hm.2)
  have hnpos : ∀ r ≤ 0, g r = 0 := fun r hr =>
    profile_zero hs (fun hm => (hA.trans hm.1).not_ge hr)
  have hcut : (∫ r, e r * (dipoleLine g r : ℂ)) =
      ∫ r in 0..T, e r * (dipoleLine g r : ℂ) := by
    rw [intervalIntegral.integral_of_le hT.le]
    conv_lhs => rw [← setIntegral_univ]
    apply (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _))
    intro r hr
    have houtside := hr.2
    have hz : dipoleLine g r = 0 := by
      by_cases hp : 0 < r
      · have hrT : T < r := lt_of_not_ge fun hle => houtside ⟨hp, hle⟩
        rw [dipoleLine_eq_ray g hp, hout r hrT]
        have hzero : (∫ x in Ioi r, g x / x^2) = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact (show g x / x^2 = 0 by rw [hout x (hrT.trans hx), zero_div])
        rw [hzero, mul_zero, sub_zero]
      · exact dipoleLine_of_nonpos hnpos (le_of_not_gt hp)
    simp [hz]
  change (∫ r in 0..T, e r * (g r : ℂ) -
      2 * (h r : ℂ) * rayPrimitive q r) = _
  simp_rw [mul_assoc (2 : ℂ)]
  rw [intervalIntegral.integral_sub h1 (h2.const_mul 2), intervalIntegral.integral_const_mul,
    ← hIBP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h3.const_mul 2),
    hcut, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [dipoleLine_eq_rim hr.1 hr.2 hout]
  have hPr : P r = ((∫ x in r..T, h x : ℝ) : ℂ) := by
    unfold P
    rw [intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_of_le hr.2]
    exact integral_ofReal (𝕜 := ℂ) (f := h)
  push_cast
  rw [hPr]
  change _ = e r * ((g r : ℂ) - 2 * (r : ℂ) * ((∫ x in r..T, h x : ℝ) : ℂ))
  ring

private theorem dipole_harmonic_dir (H : Harmonics) (i : Fin 3) (k : Space3)
    (hk : k ≠ 0) :
    H.atMode (scalarDipoleMode i) k =
      ‖k‖ * H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k) := by
  let Y := H.atMode (scalarDipoleMode i)
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have h : Y (‖k‖⁻¹ • k) = ‖k‖⁻¹ * Y k := by
    simpa only [Y, scalarDipoleMode, Harmonics.atMode, pow_one] using
      H.homogeneous 1 i ‖k‖⁻¹ k
  rw [show H.atMode (scalarDipoleMode i) = Y from rfl, h, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

/-- The signed kernel is the conjugated Fourier transform of the complete
dipole line. The fixed-mark endpoint occurs in the ray primitive. -/
theorem scalarDipoleSignedBandKernel_fourier (H : Harmonics) (i : Fin 3)
    {k : Space3} (hk : k ≠ 0) (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) :
    scalarDipoleSignedBandKernel H i k I g =
      (solid.real univ : ℂ) * (H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        cis (-(‖k‖ * (2*I.center))) * (Real.sqrt (2*Real.pi) : ℂ) *
          conj (transform1 (dipoleLine g) (2*‖k‖)) := by
  let T := 2*I.center
  set q := ‖k‖ with hqdef
  let Y : ℂ := H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k)
  let D : ℂ := (solid.real univ : ℂ) * Y * cis (-(q*T))
  let F (r : ℝ) : ℂ := cis (2*q*r) * (g r : ℂ) - 2 * ((g r / r^2 : ℝ) : ℂ) * rayPrimitive q r
  have hq : q ≠ 0 := norm_ne_zero_iff.mpr hk
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hcut : (∫ r in Ioi (0 : ℝ), deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ)) =
      ∫ r in Ioc 0 T, deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hr => hr.1)
      (fun r hr => by
        have hgt : T < r := lt_of_not_ge fun h => hr.2 ⟨hr.1, h⟩
        rw [profile_zero hs (fun hm => (hB.trans hgt).not_gt hm.2), Complex.ofReal_zero, mul_zero])
  have hpoint (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) T) :
      deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ) = D * F r := by
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [(scalarDipoleConeKernel_hasDerivAt H i hk T hr.1).deriv]
    simp only [dipole_mark_characteristic_eq, dipole_harmonic_dir H i k hk, Complex.ofReal_mul]
    have h1 : cis (‖k‖ * (2 * r - T)) = cis (-(q*T)) * cis (2*q*r) := by
      rw [mul_cis]
      congr 1
      rw [← hqdef]
      ring
    have h2 : cis (‖k‖ * -T) = cis (-(q*T)) := by rw [← hqdef, mul_neg]
    rw [h1, h2]
    rw [← hqdef]
    unfold D F rayPrimitive
    change -Complex.I * ((q : ℂ) * Y) / (q : ℂ)^2 * _ * _ = _
    push_cast
    field_simp [hqc, hrc, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq, show Complex.I ^ (3 : ℕ) = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
      show Complex.I ^ (4 : ℕ) = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num]
    ring
  have hkern := scalarDipoleConeKernel_signedFlux H i hk I hg hs
  change (∫ r in Ioi (0 : ℝ), deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ)) =
    scalarDipoleSignedBandKernel H i k I g at hkern
  rw [← hkern, hcut, setIntegral_congr_fun measurableSet_Ioc hpoint, integral_const_mul,
    ← intervalIntegral.integral_of_le hT.le]
  have hF := dipole_ray_integral hg.continuous hs hq
  change (∫ r in 0..T, F r) = _ at hF
  rw [hF, positive_fourier_integral (dipoleLine_integrable hg.continuous
    (hg.continuous.integrable_of_hasCompactSupport (compact_profile hs)))]
  unfold D
  ring

private theorem dipole_fourier_constant :
    fourierFactor * solid.real univ * Real.sqrt (2*Real.pi) = 4 := by
  rw [fourierFactor, show solid.real univ = 4 * Real.pi from QG.Geometry.angular_mass,
    mul_right_comm, mul_assoc 2, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp [Real.pi_ne_zero]

private theorem dipole_density_constant (c : Constants) (q : ℝ) (hq : 0 < q) :
    Real.sqrt (c.hbar*q) / (Real.sqrt 2 * q) = c.hbar / Real.sqrt (2*c.hbar*q) := by
  have hpos : 0 < c.hbar*q := mul_pos c.quantum hq
  rw [show 2*c.hbar*q = 2*(c.hbar*q) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  field_simp [hq.ne', (Real.sqrt_pos.2 hpos).ne']
  exact Real.sq_sqrt hpos.le

private theorem dipole_integrands (c : Constants) (H : Harmonics) (I : Band) (i : Fin 3)
    (z : Amp) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) (k : Space3) :
    (fourierFactor : ℂ) * (scalarDipoleSignedBandKernel H i k I g *
       scalarDipoleAnnularDensity c z k) =
      (c.hbar : ℂ) * Complex.I * conj (conj (z k sc) * scalarDipoleAmplitude c H I i g k sc) := by
  by_cases hk : k = 0
  · subst k
    rw [scalarDipoleAmplitude_scalar]
    simp [scalarDipoleAnnularDensity, annularScalar]
  · have hq : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hA : scalarDipoleAnnularDensity c z k =
        ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc := by
      have h := congrArg Complex.ofReal (dipole_density_constant c ‖k‖ hq)
      push_cast at h
      rw [scalarDipoleAnnularDensity, annularScalar, toEnergy, weightedAmp, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_mul, mul_div_right_comm, h]
    have hC := congrArg Complex.ofReal dipole_fourier_constant
    push_cast at hC
    rw [scalarDipoleSignedBandKernel_fourier H i hk I hg hs, hA, scalarDipoleAmplitude_scalar]
    simp only [map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, map_ofNat,
      Complex.conj_I, conj_cis]
    calc
      _ = ((fourierFactor : ℂ) * (solid.real univ : ℂ) * (Real.sqrt (2*Real.pi) : ℂ)) *
          ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc *
          (H.atMode (scalarDipoleMode i) (‖k‖⁻¹ • k) : ℂ) *
          cis (-(‖k‖ * (2*I.center))) * conj (transform1 (dipoleLine g) (2*‖k‖)) := by ring
      _ = _ := by
        rw [hC]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Evaluation of the signed-band integral as the physical symplectic pairing
with the reconstructed scalar dipole. This identity uses the original test
amplitude and includes the fixed-mark endpoint. -/
theorem scalarDipoleSignedBand_pairing (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) (z : Amp) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) :
    fourierFactor * (∫ k, scalarDipoleSignedBandKernel H i k I g *
      scalarDipoleAnnularDensity c z k ∂(volume : Measure Space3)).re =
      c.hbar * (pairAmp z (scalarDipoleAmplitude c H I i g)).im := by
  have hp : pairAmp z (scalarDipoleAmplitude c H I i g) =
      ∫ k, conj (z k sc) * scalarDipoleAmplitude c H I i g k sc := by
    unfold pairAmp
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
      intro a _ ha
      rcases a with ⟨u,v⟩ | a
      · change conj (z k (tt u v)) * scalarDipoleAmplitude c H I i g k (tt u v) = 0
        simp only [scalarDipoleAmplitude_tensor, mul_zero]
      · exact False.elim (ha (by cases a; rfl))
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [dipole_integrands c H I i z hg hs]
  rw [integral_const_mul, integral_conj, ← hp, mul_assoc]
  simp [Complex.mul_re]

/-- The scalar degree-one counterpart of
`scalarMonopoleFullBand_modeFlux`, for each of the three real dipoles and
every matched annular test on the original full compact band. -/
theorem scalarDipoleAmplitude_modeFlux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) :
    let integrand := fun r => deriv (Canonical.FlatCone.profile c H z U (scalarDipoleMode i)) r * g r
    IntegrableOn integrand (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), integrand r) =
        c.hbar * (pairAmp z (scalarDipoleAmplitude c H I i g)).im := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have h := scalarDipole_matched_annular_signedFlux c H I i hz hU hg1 hs
  exact ⟨h.1, h.2.trans (scalarDipoleSignedBand_pairing c H I i z hg1 hs)⟩

end QG.Scalar.Laboratory
