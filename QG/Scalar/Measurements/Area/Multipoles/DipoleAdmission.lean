import QG.Scalar.Measurements.Area.Multipoles.DipolePairing
import QG.Scalar.Measurements.Area.Modular.AreaInverse

/-! Inverse identification and smooth-energy admission for the scalar dipole. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate Interval SchwartzMap ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

open private dipoleLift dipoleRadial dipoleLift_amplitude dipoleRadial_measurable dipoleLift_toEnergy
  dipoleRadial_normSq dipoleLift_scalar dipoleLift_polar dipoleAngular_orthonormal
  from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private compact_iteratedDeriv from QG.Scalar.Measurements.Area.Modular.AreaInverse

private theorem dipole_compact_profile {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range) :
    HasCompactSupport g :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g) (hs.trans Ioo_subset_Icc_self)

private theorem dipole_g_zero {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range)
    {r : ℝ} (hr : r ∉ I.range) : g r = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hr (hs h))

/-- The single degree-one entry carries exactly the smooth compact profile
data required by the certified inverse. -/
theorem smoothList_scalarDipoleProfile (i : Fin 3) {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    smoothList (scalarDipoleProfile i g) I.range := by
  classical
  have hc := dipole_compact_profile hs
  refine ⟨⟨tsupport g, hc, hs, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j = scalarDipoleMode i
    · simp [scalarDipoleProfile, hj]
    · simp [scalarDipoleProfile, hj]
  · intro j n
    by_cases hj : j = scalarDipoleMode i
    · simp only [scalarDipoleProfile, hj, ite_true]
      exact hg.of_le (by simp)
    · rw [scalarDipoleProfile, ite_eq_right hj]
      exact contDiff_const (c := (0 : ℝ))
  · intro n m
    rw [tsum_eq_single (scalarDipoleMode i)]
    · simp only [scalarDipoleProfile, ite_true]
      have hi : Integrable (fun r => (iteratedDeriv n g r)^2) := by
        apply ((hg.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n g)
      exact (hi.const_mul ((((scalarDipoleMode i).degree : ℝ)+1)^m)).lintegral_lt_top
    · intro j hj
      simp [scalarDipoleProfile, hj]

private theorem transformShape_dipole (i : Fin 3) (g : ℝ → ℝ) :
    transformShape (scalarDipoleProfile i g) = scalarDipoleProfile i g := by
  classical
  funext j
  by_cases h : j = scalarDipoleMode i
  · subst j
    simp [transformShape, scalarDipoleMode]
  · have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
    simp [transformShape, scalarDipoleProfile, h, h0]

private theorem hasSum_scalarDipole_flux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    HasSum (fun j => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U j) r *
        transformShape (scalarDipoleProfile i g) j r)
      (c.hbar * (pairAmp z (scalarDipoleAmplitude c H I i g)).im) := by
  classical
  rw [transformShape_dipole, ← (scalarDipoleAmplitude_modeFlux c H I i hg hs hz hU).2]
  let f := fun j => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U j) r *
    scalarDipoleProfile i g j r
  have h0 : ∀ j ≠ scalarDipoleMode i, f j = 0 := by
    intro j hj
    simp [f, scalarDipoleProfile, hj]
  simpa only [f, scalarDipoleProfile, ite_true] using hasSum_single (scalarDipoleMode i) h0

/-- Every assigned degree-one inverse column agrees almost everywhere with
the explicit amplitude, by uniqueness against the matched annular tests. -/
theorem scalarDipoleAmplitude_inverse_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarDipoleProfile i g) I.range) :
    B.test (scalarDipoleProfile i g) =ᵐ[volume] scalarDipoleAmplitude c H I i g := by
  apply amplitude_eq_of_annular_im (B.finite _ hY).1
    (scalarDipoleAmplitude_admissible c H I i hg (dipole_compact_profile hs))
  intro z hz
  obtain ⟨U, hU, hB⟩ := B.duality z hz
  exact mul_left_cancel₀ c.quantum.ne'
    ((hB _ hY).2.unique (hasSum_scalarDipole_flux c H I i hg hs hz hU))

/-- The endpoint moment controlling the zero extension of the dipole line. -/
def scalarDipoleEndpointMoment (g : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), g r / r^2

private theorem dipole_div_sq_smooth {I : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : ContDiff ℝ ∞ (fun r => g r / r^2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases h : r = 0
  · subst r
    have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hA] with t ht
    rw [dipole_g_zero hs (show t ∉ I.range from fun hm => not_lt_of_ge ht.le hm.1), zero_div]
  · exact hg.contDiffAt.div ((contDiff_id.pow 2).contDiffAt) (pow_ne_zero _ h)

private def dipoleTail (I : Band) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in r..(2*I.center), g x / x^2

private theorem dipole_tail_deriv {I : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) (r : ℝ) :
    HasDerivAt (dipoleTail I g) (-(g r / r^2)) r := by
  have hc := (dipole_div_sq_smooth hg hs).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem dipole_tail_smooth {I : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ I.range) : ContDiff ℝ ∞ (dipoleTail I g) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (dipole_tail_deriv hg hs r).differentiableAt, ?_⟩
  have h : deriv (dipoleTail I g) = fun r => -(g r / r^2) :=
    funext fun r => (dipole_tail_deriv hg hs r).deriv
  rw [h]
  exact (dipole_div_sq_smooth hg hs).neg

private theorem dipole_tail_eq_moment {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range)
    {r : ℝ} (hr : r ≤ I.A) : dipoleTail I g r = scalarDipoleEndpointMoment g := by
  let T := 2*I.center
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  let h (x : ℝ) := g x / x^2
  have hz (x : ℝ) (hx : x ∉ I.range) : h x = 0 := by simp [h, dipole_g_zero hs hx]
  change (∫ x in r..T, h x) = ∫ x in Ioi (0 : ℝ), h x
  rw [intervalIntegral.integral_of_le (hr.trans (hAB.trans hB).le)]
  have he : ∀ s : Set ℝ, I.range ⊆ s → (∫ x, h x) = ∫ x in s, h x := by
    intro s hs'
    conv_lhs => rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      (fun x hx => hz x fun hmem => hx.2 (hs' hmem))
  rw [← he (Ioc r T) (fun x hx => ⟨hr.trans_lt hx.1, (hx.2.trans hB).le⟩),
    ← he (Ioi 0) (fun x hx => hA.trans hx.1)]

private theorem dipole_tail_eq_zero {I : Band} {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range)
    {r : ℝ} (hr : I.B ≤ r) : dipoleTail I g r = 0 := by
  let T := 2*I.center
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  change (∫ x in r..T, g x / x^2) = 0
  calc
    _ = ∫ x in r..T, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : I.B ≤ x := (le_min hr hB.le).trans hx.1
      change g x / x^2 = 0
      rw [dipole_g_zero hs (fun hm => hm.2.not_ge hx'), zero_div]
    _ = 0 := intervalIntegral.integral_zero

private def dipoleLineSmoothExtension (I : Band) (g : ℝ → ℝ) (r : ℝ) :=
  g r - 2 * r * dipoleTail I g r

private theorem dipole_line_extension_smooth {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    ContDiff ℝ ∞ (dipoleLineSmoothExtension I g) :=
  hg.sub ((contDiff_const.mul contDiff_id).mul (dipole_tail_smooth hg hs))

private theorem dipole_line_extension_pos {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : 0 < r) :
    dipoleLine g r = dipoleLineSmoothExtension I g r := by
  let T := 2*I.center
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hout : ∀ r > T, g r = 0 := fun r hr =>
    dipole_g_zero hs (fun hm => (hB.trans hr).not_gt hm.2)
  by_cases h : r ≤ T
  · exact dipoleLine_eq_rim hr h hout
  · have ht := lt_of_not_ge h
    rw [dipoleLine_eq_ray g hr, dipoleLineSmoothExtension, dipole_tail_eq_zero hs (hB.trans ht).le]
    have hzero : (∫ x in Ioi r, g x / x^2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (show g x / x^2 = 0 by rw [hout x (ht.trans hx), zero_div])
    rw [hzero]

private theorem dipole_line_endpoint {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r ≤ I.A) :
    dipoleLineSmoothExtension I g r = -2 * r * scalarDipoleEndpointMoment g := by
  rw [dipoleLineSmoothExtension, dipole_tail_eq_moment hs hr,
    dipole_g_zero hs (fun hm => hm.1.not_ge hr)]
  ring

private theorem dipole_line_nonpos {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r ≤ 0) : dipoleLine g r = 0 := by
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  exact dipoleLine_of_nonpos
    (fun x hx => dipole_g_zero hs (fun hm => (hA.trans hm.1).not_ge hx)) hr

/-- With zero endpoint moment the physical zero-extended line belongs to the
same smooth compact profile class needed by the Schwartz transform theorem. -/
theorem scalarDipoleLine_smoothCompact_of_endpointMoment_zero {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (hm : scalarDipoleEndpointMoment g = 0) :
    ContDiff ℝ ∞ (dipoleLine g) ∧ HasCompactSupport (dipoleLine g) := by
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have he : dipoleLine g = dipoleLineSmoothExtension I g := by
    funext r
    by_cases hr : 0 < r
    · exact dipole_line_extension_pos hs hr
    · rw [dipole_line_nonpos hs (le_of_not_gt hr),
        dipole_line_endpoint hs ((le_of_not_gt hr).trans hA.le), hm, mul_zero]
  refine ⟨he.symm ▸ dipole_line_extension_smooth hg hs, ?_⟩
  rw [he]
  refine HasCompactSupport.intro (isCompact_Icc (a := I.A) (b := I.B)) fun r hr => ?_
  by_cases ha : I.A ≤ r
  · have hb : I.B < r := lt_of_not_ge fun hle => hr ⟨ha, hle⟩
    rw [dipoleLineSmoothExtension, dipole_tail_eq_zero hs hb.le,
      dipole_g_zero hs (fun hin => hb.not_gt hin.2), mul_zero, sub_zero]
  · rw [dipole_line_endpoint hs (le_of_not_ge ha), hm, mul_zero]

private def weightedDipoleRadial (c : Constants) (I : Band) (F : ℝ → ℂ) (m : ℕ) (r : ℝ) : ℂ :=
  (Real.sqrt (1 + r^2) ^ m : ℝ) • (Real.sqrt (c.hbar*r) • dipoleRadial c I F r)

private theorem weightedDipoleRadial_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) (g : ℝ → ℝ) (m : ℕ) :
    xWeight m (toEnergy c (scalarDipoleAmplitude c H I i g)) =
      dipoleLift H i (weightedDipoleRadial c I (transform1 (dipoleLine g)) m) := by
  unfold scalarDipoleAmplitude
  rw [dipoleLift_toEnergy]
  funext k a
  rcases a with ⟨u,v⟩ | a
  · simp [xWeight, weightedAmp, dipoleLift]
  · cases a
    change bracket k ^ m • dipoleLift H i _ k sc = dipoleLift H i _ k sc
    rw [dipoleLift_scalar, dipoleLift_scalar]
    simp only [weightedDipoleRadial, bracket, Complex.real_smul]
    ring

private theorem weightedDipoleRadial_measurable (c : Constants) (I : Band) {F : ℝ → ℂ}
    (hF : Measurable F) (m : ℕ) : Measurable (weightedDipoleRadial c I F m) :=
  (by fun_prop : Measurable (fun r : ℝ => Real.sqrt (1 + r^2)^m)).smul
    ((by fun_prop : Measurable (fun r : ℝ => Real.sqrt (c.hbar*r))).smul
      (dipoleRadial_measurable c I hF))

private theorem weightedDipoleRadial_normSq (c : Constants) (I : Band)
    (F : ℝ → ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖weightedDipoleRadial c I F m r‖^2 = (1+r^2)^m * (8 * ‖F (2*r)‖^2) := by
  rw [weightedDipoleRadial, norm_smul, norm_smul, Real.norm_of_nonneg
    (pow_nonneg (Real.sqrt_nonneg _) _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, ← pow_mul, mul_comm m (2 : ℕ), pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ 1+r^2), Real.sq_sqrt (mul_nonneg c.quantum.le hr.le)]
  congr 1
  calc
    _ = (c.hbar / r) * (r^2 * ‖dipoleRadial c I F r‖^2) := by field_simp [hr.ne']
    _ = _ := by
      rw [dipoleRadial_normSq c I F hr]
      field_simp [c.quantum.ne', hr.ne']
      ring

private theorem radial_weight_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r^2 * (1+r^2)^m ≤ (2 : ℝ)^m * (1 + ‖2*r‖^(2*m+2)) := by
  by_cases h : r ≤ 1
  · have hs : r^2 ≤ 1 := by nlinarith
    have hpow : (1+r^2)^m ≤ (2:ℝ)^m := by gcongr; linarith
    calc
      _ ≤ 1 * (2 : ℝ)^m := by gcongr
      _ ≤ _ := by simp only [one_mul]; exact le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg (2*r)) (2*m+2)])
  · have hr₁ : 1 ≤ r := le_of_lt (not_le.mp h)
    have hr₂ : 1 ≤ r^2 := by nlinarith
    have hpow : (1+r^2)^m ≤ (2*r^2)^m := by gcongr; linarith
    calc
      _ ≤ r^2 * (2*r^2)^m := by gcongr
      _ = (2:ℝ)^m * r^(2*m+2) := by rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ (2:ℝ)^m * ‖2*r‖^(2*m+2) := by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        linarith
      _ ≤ _ := by gcongr; linarith

private theorem schwartz_dipole_radial (c : Constants) (I : Band) (F : 𝓢(ℝ, ℂ)) (m : ℕ) :
    IntegrableOn (fun r : ℝ => r^2 * ‖weightedDipoleRadial c I F m r‖^2) (Ioi 0) := by
  let M := SchwartzMap.seminorm ℝ 0 0 F
  have hM : 0 ≤ M := apply_nonneg _ _
  let G (r : ℝ) := ‖r‖^(2*m+2) * ‖F r‖
  have hG : Integrable G := F.integrable_pow_mul volume _
  have hV : Integrable (fun r : ℝ => (8 * (2:ℝ)^m * M) * (‖F (2*r)‖ + G (2*r))) :=
    (((F.integrable (μ := volume)).norm.add hG).comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).const_mul _
  apply hV.integrableOn.mono' ((measurable_id.pow_const 2).mul
    ((weightedDipoleRadial_measurable c I F.continuous.measurable m).norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  have hF : ‖F (2*r)‖ ≤ M := F.norm_le_seminorm ℝ _
  change ‖r^2 * ‖weightedDipoleRadial c I F m r‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity), weightedDipoleRadial_normSq c I F m hp]
  calc
    _ = 8 * (r^2 * (1+r^2)^m) * (‖F (2*r)‖ * ‖F (2*r)‖) := by ring
    _ ≤ 8 * ((2:ℝ)^m * (1+‖2*r‖^(2*m+2))) * (M * ‖F (2*r)‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (radial_weight_le m hp.le) (by norm_num))
        (mul_le_mul_of_nonneg_right hF (norm_nonneg _)) (by positivity) (by positivity)
    _ = _ := by unfold G; ring

/-- The reconstructed energy amplitude has every canonical polynomial
weight when the endpoint moment vanishes. -/
theorem scalarDipoleAmplitude_smoothEnergy_of_endpointMoment_zero (c : Constants)
    (H : Harmonics) (I : Band) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (hm : scalarDipoleEndpointMoment g = 0) :
    SmoothEnergy (toEnergy c (scalarDipoleAmplitude c H I i g)) := by
  obtain ⟨hc, hK⟩ := scalarDipoleLine_smoothCompact_of_endpointMoment_zero hg hs hm
  obtain ⟨F, hF⟩ := transform1_schwartz hc hK
  intro m
  unfold X
  rw [weightedDipoleRadial_eq, ← hF]
  exact dipoleLift_amplitude H i (weightedDipoleRadial_measurable c I F.continuous.measurable m)
    (schwartz_dipole_radial c I F m)

/-- A certified inverse admits every smooth compact scalar dipole profile
whose endpoint moment is zero. -/
theorem scalarDipoleAmplitude_admitted_of_endpointMoment_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarDipoleProfile i g) I.range) (hm : scalarDipoleEndpointMoment g = 0) :
    B.Admitted (scalarDipoleProfile i g) := by
  have hEq := scalarDipoleAmplitude_inverse_eq B i hg hs hY
  have hS := scalarDipoleAmplitude_smoothEnergy_of_endpointMoment_zero c H I i hg hs hm
  refine ⟨hY, fun m => ?_⟩
  have hm' : xWeight m (toEnergy c (B.test (scalarDipoleProfile i g))) =ᵐ[volume]
      xWeight m (toEnergy c (scalarDipoleAmplitude c H I i g)) :=
    hEq.mono fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  exact ⟨fun j => (hS m).1 j |>.ae_eq (hm'.fun_comp fun v => v j).symm,
    ((hS m).2.and hm').mono fun k ⟨hsk, hk⟩ => hk ▸ hsk⟩

private theorem dipole_line_extension_right {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : I.B ≤ r) :
    dipoleLineSmoothExtension I g r = 0 := by
  rw [dipoleLineSmoothExtension, dipole_tail_eq_zero hs hr,
    dipole_g_zero hs (fun hm => hm.2.not_ge hr), mul_zero, sub_zero]

private theorem dipole_line_extension_deriv_left {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r < I.A) :
    deriv (dipoleLineSmoothExtension I g) r = -2 * scalarDipoleEndpointMoment g := by
  have he : dipoleLineSmoothExtension I g =ᶠ[𝓝 r]
      fun x => (-2 * scalarDipoleEndpointMoment g) * x := by
    filter_upwards [Iio_mem_nhds hr] with x hx
    rw [dipole_line_endpoint hs hx.le]
    ring
  rw [he.deriv_eq]
  simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (-2 * scalarDipoleEndpointMoment g)).deriv)

private theorem dipole_line_extension_deriv_right {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : I.B < r) :
    deriv (dipoleLineSmoothExtension I g) r = 0 := by
  have he : dipoleLineSmoothExtension I g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact dipole_line_extension_right hs hx.le
  rw [he.deriv_eq, deriv_const]

/-- The regular part of the second derivative of the zero-extended dipole
line is a smooth compact function. Its distributional point mass is captured
separately by the endpoint moment. -/
def scalarDipoleLineSecond (I : Band) (g : ℝ → ℝ) : ℝ → ℝ :=
  deriv (deriv (dipoleLineSmoothExtension I g))

private theorem scalarDipoleLineSecond_zero {I : Band} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r ∉ Icc I.A I.B) :
    scalarDipoleLineSecond I g r = 0 := by
  unfold scalarDipoleLineSecond
  by_cases ha : I.A ≤ r
  · have hb : I.B < r := lt_of_not_ge fun hle => hr ⟨ha, hle⟩
    have he : deriv (dipoleLineSmoothExtension I g) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hb] with x hx
      exact dipole_line_extension_deriv_right hs hx
    rw [he.deriv_eq, deriv_const]
  · have he : deriv (dipoleLineSmoothExtension I g) =ᶠ[𝓝 r]
        fun _ => -2 * scalarDipoleEndpointMoment g := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge ha)] with x hx
      exact dipole_line_extension_deriv_left hs hx
    rw [he.deriv_eq, deriv_const]

private theorem scalarDipoleLineSecond_smoothCompact {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    ContDiff ℝ ∞ (scalarDipoleLineSecond I g) ∧ HasCompactSupport (scalarDipoleLineSecond I g) :=
  ⟨(dipole_line_extension_smooth hg hs).deriv'.deriv',
    HasCompactSupport.intro isCompact_Icc (fun _ hr => scalarDipoleLineSecond_zero hs hr)⟩

private theorem FourierRay_IBP {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {T : ℝ} (hT : u T = 0)
    (ξ : ℝ) :
    (∫ r in 0..T, cis (-ξ*r) * ((deriv u r : ℝ) : ℂ)) =
      -(u 0 : ℂ) + (Complex.I * (ξ : ℂ)) * ∫ r in 0..T, cis (-ξ*r) * (u r : ℂ) := by
  let E (r : ℝ) := cis (-ξ*r)
  let J : ℂ := Complex.I * (ξ : ℂ)
  have hE (r : ℝ) : HasDerivAt E (-J * E r) r := by
    simpa only [E, J, Complex.ofReal_neg, mul_neg, neg_mul] using
      QG.Scalar.Barriers.hasDerivAt_cis (-ξ) r
  have hU (r : ℝ) : HasDerivAt (fun r => (u r : ℂ)) ((deriv u r : ℝ) : ℂ) r :=
    (((hu.differentiable (by decide)) r).hasDerivAt).ofReal_comp
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun r => (hE r).continuousAt
  have hE'c : Continuous (fun r => -J * E r) := continuous_const.mul hEc
  have hUc := Complex.continuous_ofReal.comp hu.continuous
  have hU'c := Complex.continuous_ofReal.comp (hu.continuous_deriv (by decide))
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hEc.continuousOn hUc.continuousOn (fun r _ => hE r) (fun r _ => hU r)
    (hE'c.intervalIntegrable 0 T) (hU'c.intervalIntegrable 0 T)
  change (∫ r in 0..T, E r * ((deriv u r : ℝ) : ℂ)) = -(u 0 : ℂ) + J * ∫ r in 0..T, E r * (u r : ℂ)
  simp only [Function.comp_apply] at hIBP
  rw [hIBP, hT]
  simp only [Complex.ofReal_zero, mul_zero, zero_sub, show E 0 = 1 by simp [E, cis], one_mul,
    mul_assoc, neg_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, sub_neg_eq_add]

private theorem full_integral_eq_interval {F : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ r ∉ Ioc 0 T, F r = 0) : (∫ r, F r) = ∫ r in 0..T, F r := by
  rw [intervalIntegral.integral_of_le hT]
  conv_lhs => rw [← setIntegral_univ]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    (fun r hr => h r hr.2)

/-- Exact large-frequency identity. The constant term is the slope jump of
the zero-extended dipole line. The remaining transform is Schwartz. -/
theorem scalarDipoleLine_fourier_endpoint (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (ξ : ℝ) :
    (ξ : ℂ)^2 * transform1 (dipoleLine g) ξ =
      (2 * (scalarDipoleEndpointMoment g : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ) -
        transform1 (scalarDipoleLineSecond I g) ξ := by
  let T := 2*I.center
  let u := dipoleLineSmoothExtension I g
  let E (r : ℝ) := cis (-ξ*r)
  let J : ℂ := Complex.I * (ξ : ℂ)
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hu : ContDiff ℝ ∞ u := dipole_line_extension_smooth hg hs
  have huT : u T = 0 := dipole_line_extension_right hs hB.le
  have hu0 : u 0 = 0 := by
    change dipoleLineSmoothExtension I g 0 = 0
    rw [dipole_line_endpoint hs hA.le, mul_zero, zero_mul]
  have hdT : deriv u T = 0 := dipole_line_extension_deriv_right hs hB
  have hd0 : deriv u 0 = -2 * scalarDipoleEndpointMoment g :=
    dipole_line_extension_deriv_left hs hA
  have hlcut : (∫ r, E r * (dipoleLine g r : ℂ)) = ∫ r in 0..T, E r * (u r : ℂ) := by
    rw [full_integral_eq_interval hT.le]
    · rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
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
  have hscut : (∫ r, E r * (scalarDipoleLineSecond I g r : ℂ)) =
      ∫ r in 0..T, E r * ((deriv (deriv u) r : ℝ) : ℂ) := by
    apply full_integral_eq_interval hT.le
    intro r hr
    have hn : r ∉ Icc I.A I.B := fun h => hr ⟨hA.trans_le h.1, h.2.trans hB.le⟩
    rw [scalarDipoleLineSecond_zero hs hn, Complex.ofReal_zero, mul_zero]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hdu1 : ContDiff ℝ 1 (deriv u) := (contDiff_infty_iff_deriv.mp hu).2.of_le (by simp)
  have h1 := FourierRay_IBP hu1 huT ξ
  have h2 := FourierRay_IBP hdu1 hdT ξ
  have hi := dipoleLine_integrable hg.continuous
    (hg.continuous.integrable_of_hasCompactSupport (dipole_compact_profile hs))
  obtain ⟨hc, hK⟩ := scalarDipoleLineSecond_smoothCompact hg hs
  have hi' : Integrable (scalarDipoleLineSecond I g) := hc.continuous.integrable_of_hasCompactSupport hK
  rw [transform1_of_integrable hi, transform1_of_integrable hi']
  change (ξ : ℂ)^2 * ((∫ r, E r * (dipoleLine g r : ℂ)) / _) =
      _ / _ - ((∫ r, E r * (scalarDipoleLineSecond I g r : ℂ)) / _)
  rw [hlcut, hscut]
  change (∫ r in 0..T, E r * ((deriv u r : ℝ) : ℂ)) = -(u 0 : ℂ) + J * _ at h1
  change (∫ r in 0..T, E r * ((deriv (deriv u) r : ℝ) : ℂ)) = -((deriv u 0 : ℝ) : ℂ) + J * _ at h2
  rw [h2, h1, hu0, hd0]
  push_cast
  unfold J
  have hsqrt : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hsqrt]
  ring_nf
  simp only [Complex.I_sq, E, neg_mul]
  ring

private theorem dipole_radial_integrable_of_amplitude (H : Harmonics) (i : Fin 3)
    {R : ℝ → ℂ} (h : Amplitude (dipoleLift H i R)) :
    IntegrableOn (fun r => r^2 * ‖R r‖^2) (Ioi 0) := by
  let V (k : Space3) := ‖dipoleLift H i R k sc‖^2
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
          (H.atMode (scalarDipoleMode i) n.val * H.atMode (scalarDipoleMode i) n.val) * ‖R r.val‖^2 := by
        unfold V
        rw [dipoleLift_polar H i R n r.property, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, pow_two]
      simp_rw [he']
      simp [integral_mul_const, dipoleAngular_orthonormal]
  have hp : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val^2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  unfold Measure.volumeIoiPow at hR
  have h' := (integrable_withDensity_iff_integrable_smul' hp
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hR
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  change Integrable (fun r : Ioi (0 : ℝ) => r.val^2 * ‖R r.val‖^2)
    ((volume : Measure ℝ).comap Subtype.val)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using h'

/-- The high-frequency limit is exactly the endpoint slope jump, in the
canonical truncated-Fourier convention. -/
theorem scalarDipoleLine_fourier_endpoint_limit (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Tendsto (fun ξ : ℝ => (ξ : ℂ)^2 * transform1 (dipoleLine g) ξ) atTop
      (𝓝 ((2 * (scalarDipoleEndpointMoment g : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ))) := by
  obtain ⟨hc, hK⟩ := scalarDipoleLineSecond_smoothCompact hg hs
  obtain ⟨F, hF⟩ := transform1_schwartz hc hK
  have ht := F.tendsto_cocompact.mono_left atTop_le_cocompact
  rw [hF] at ht
  simp_rw [scalarDipoleLine_fourier_endpoint I hg hs]
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

/-- A nonzero endpoint moment already obstructs the first additional
canonical energy weight. -/
theorem scalarDipoleAmplitude_endpointMoment_zero_of_firstWeight (c : Constants)
    (H : Harmonics) (I : Band) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hX : X 1 (toEnergy c (scalarDipoleAmplitude c H I i g))) :
    scalarDipoleEndpointMoment g = 0 := by
  by_contra hM
  let C : ℂ := (2 * (scalarDipoleEndpointMoment g : ℂ)) / (Real.sqrt (2*Real.pi) : ℂ)
  let F := transform1 (dipoleLine g)
  let K : ℝ := ‖C‖^2 / 8
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hM))
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have hK : 0 < K := div_pos (pow_pos (norm_pos_iff.mpr hC) 2) (by norm_num)
  have ht0 : Tendsto (fun ξ : ℝ => (ξ : ℂ)^2 * F ξ) atTop (𝓝 C) :=
    scalarDipoleLine_fourier_endpoint_limit I hg hs
  have ht : Tendsto (fun r : ℝ => ‖((2*r : ℝ) : ℂ)^2 * F (2*r)‖) atTop (𝓝 ‖C‖) :=
    (ht0.comp ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).2 tendsto_id)).norm
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hC))))
  let S := max R 1
  have hS : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  unfold X at hX
  rw [weightedDipoleRadial_eq] at hX
  have hI := (dipole_radial_integrable_of_amplitude H i hX).mono_set
    (show Ioi S ⊆ Ioi 0 from fun _ hr => hS.trans hr)
  have hConstant : IntegrableOn (fun _ : ℝ => K) (Ioi S) := by
    apply hI.mono' stronglyMeasurable_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hS.trans hr
    have hd : ‖C‖ / 2 < ‖((2*r : ℝ) : ℂ)^2 * F (2*r)‖ :=
      hR r ((le_max_left R 1).trans hr.le)
    have hD : (‖C‖ / 2)^2 ≤ ‖((2*r : ℝ) : ℂ)^2 * F (2*r)‖^2 :=
      pow_le_pow_left₀ (by positivity) hd.le _
    change ‖K‖ ≤ r^2 * ‖weightedDipoleRadial c I F 1 r‖^2
    rw [Real.norm_of_nonneg hK.le, weightedDipoleRadial_normSq c I F 1 hp, pow_one]
    calc
      K = ((‖C‖ / 2)^2) / 2 := by unfold K; ring
      _ ≤ ‖((2*r : ℝ) : ℂ)^2 * F (2*r)‖^2 / 2 := by gcongr
      _ = 8 * r^4 * ‖F (2*r)‖^2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        ring
      _ ≤ _ := by
        calc
          _ = r^2 * (r^2 * (8 * ‖F (2*r)‖^2)) := by ring
          _ ≤ _ := by gcongr; linarith
  have hz : K = 0 := by
    rcases (integrableOn_const_iff (C := K)).mp hConstant with h | h
    · exact enorm_eq_zero.mp h
    · rw [Real.volume_Ioi] at h
      exact (lt_irrefl _ h).elim
  exact hK.ne' hz

/-- Smooth-energy admission of a certified scalar dipole is exactly the
vanishing endpoint moment on the compact band class. -/
theorem scalarDipoleAmplitude_admitted_iff_endpointMoment_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 3) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarDipoleProfile i g) I.range) :
    B.Admitted (scalarDipoleProfile i g) ↔ scalarDipoleEndpointMoment g = 0 := by
  refine ⟨fun h => ?_, scalarDipoleAmplitude_admitted_of_endpointMoment_zero B i hg hs hY⟩
  apply scalarDipoleAmplitude_endpointMoment_zero_of_firstWeight c H I i hg hs
  have hEq := scalarDipoleAmplitude_inverse_eq B i hg hs hY
  have he : xWeight 1 (toEnergy c (B.test (scalarDipoleProfile i g))) =ᵐ[volume]
      xWeight 1 (toEnergy c (scalarDipoleAmplitude c H I i g)) :=
    hEq.mono fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  exact ⟨fun j => (h.2 1).1 j |>.ae_eq (he.fun_comp fun v => v j),
    ((h.2 1).2.and he).mono fun k ⟨hsk, hk⟩ => hk ▸ hsk⟩

/-- Every band has a smooth compact dipole with positive endpoint moment.
Its two finite amplitude norms follow from the inverse's frozen clauses,
while smooth-energy admission fails. -/
theorem exists_scalarDipoleProfile_finite_not_admitted {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i : Fin 3) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ I.range ∧
      0 < scalarDipoleEndpointMoment g ∧
      Amplitude (B.test (scalarDipoleProfile i g)) ∧
      Amplitude (toEnergy c (B.test (scalarDipoleProfile i g))) ∧
      ¬ B.Admitted (scalarDipoleProfile i g) := by
  let g : ContDiffBump I.center := ⟨I.width/4, I.width/2, by linarith [I.inside.1],
    by linarith [I.inside.1]⟩
  have hg : ContDiff ℝ ∞ (g : ℝ → ℝ) := g.contDiff
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hs : tsupport (g : ℝ → ℝ) ⊆ I.range := by
    rw [g.tsupport_eq]
    intro r hr
    have hd := Metric.mem_closedBall.mp hr
    rw [Real.dist_eq, abs_le] at hd
    change -(I.width/2) ≤ r-I.center ∧ r-I.center ≤ I.width/2 at hd
    unfold Band.range Band.A Band.B
    exact ⟨by linarith [hd.1, I.inside.1], by linarith [hd.2, I.inside.1]⟩
  have hgc : g I.center = 1 := g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)
  have hMoment : 0 < scalarDipoleEndpointMoment g := by
    unfold scalarDipoleEndpointMoment
    have hcut : (∫ r in Ioi (0 : ℝ), g r / r^2) = ∫ r in I.A..I.B, g r / r^2 := by
      rw [intervalIntegral.integral_of_le hAB.le]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hr => hA.trans hr.1)
      intro r hr
      rw [dipole_g_zero hs (fun hm => hr.2 ⟨hm.1, hm.2.le⟩), zero_div]
    rw [hcut]
    apply intervalIntegral.integral_pos hAB (dipole_div_sq_smooth hg hs).continuous.continuousOn
    · exact fun r _ => div_nonneg g.nonneg (sq_nonneg r)
    · have hcenter : 0 < I.center := hA.trans (sub_lt_self _ I.inside.1)
      refine ⟨I.center, ⟨(sub_lt_self _ I.inside.1).le, (lt_add_of_pos_right _ I.inside.1).le⟩, ?_⟩
      rw [hgc]
      positivity
  have hY := smoothList_scalarDipoleProfile i hg hs
  exact ⟨g, hg, hs, hMoment, (B.finite _ hY).1, (B.finite _ hY).2, fun hA' =>
    hMoment.ne' ((scalarDipoleAmplitude_admitted_iff_endpointMoment_zero B i hg hs hY).mp hA')⟩

end QG.Scalar.Laboratory
