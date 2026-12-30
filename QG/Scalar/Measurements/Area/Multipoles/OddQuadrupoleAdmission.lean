import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleLiftEnergy
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAdmission

/-! The exact smooth-energy endpoint condition of the odd quadrupole inverse. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace QG.Scalar.Laboratory

open private oddQuadrupoleCutProfile from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverseRadial
open private oddQuadrupoleLift_amplitude from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
open private oddQuadrupoleLift_radial_norm weightedOddQuadrupoleRadial_eq from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleLiftEnergy
open private quadrupole_tail_smooth cutConeLine cutConeLine_integrable cutConeLine_fourier_deriv
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy
open private quadrupole_profile_div_continuous from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private transform1_atTop_zero from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAdmission
open private weightedDipoleRadial weightedDipoleRadial_normSq weightedDipoleRadial_measurable
  schwartz_dipole_radial from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission

/-- The quadratic coefficient at the tip of the odd inverse line is minus
four times this inverse-cube moment. -/
def oddQuadrupoleTipMoment (I : Band) (g : ℝ → ℝ) : ℝ :=
  ∫ r in 0..(2 * I.center), g r / r^3

private theorem oddQuadrupoleCutProfile_smooth (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    ContDiff ℝ ∞ (oddQuadrupoleCutProfile (2 * I.center) g) := by
  unfold oddQuadrupoleCutProfile
  have hp := quadrupole_tail_smooth I hg hs 3
  fun_prop

private theorem oddQuadrupoleCutProfile_left (I : Band) {g : ℝ → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : r ≤ I.A) :
    oddQuadrupoleCutProfile (2 * I.center) g r = -4 * r^2 * oddQuadrupoleTipMoment I g := by
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hleft (x : ℝ) (hx : x ≤ I.A) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.not_ge hx)
  have hzero : (∫ x in r..(0 : ℝ), g x / x^3) = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx => by
      rw [hleft x (hx.2.trans (max_le hr hA.le)), zero_div])
  have hp := quadrupole_profile_div_continuous hg hs 3
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hp.intervalIntegrable (μ := volume) r 0) (hp.intervalIntegrable 0 (2 * I.center))
  rw [hzero, zero_add] at he
  simp only [oddQuadrupoleCutProfile, hleft r hr, zero_sub, ← he, oddQuadrupoleTipMoment, neg_mul]

private theorem oddQuadrupoleCutProfile_right (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ I.range) {r : ℝ} (hr : I.B ≤ r) :
    oddQuadrupoleCutProfile (2 * I.center) g r = 0 := by
  have hB : I.B < 2 * I.center := by unfold Band.B; linarith [I.inside.2]
  have hright (x : ℝ) (hx : I.B ≤ x) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.not_ge hx)
  have hz : (∫ x in r..(2 * I.center), g x / x^3) = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx => by
      rw [hright x ((le_min hr hB.le).trans hx.1.le), zero_div])
  simp [oddQuadrupoleCutProfile, hright r hr, hz]

theorem oddQuadrupoleLine_smoothCompact_of_tipMoment_zero {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hMoment : oddQuadrupoleTipMoment I g = 0) :
    ContDiff ℝ ∞ (oddQuadrupoleLine I g) ∧ HasCompactSupport (oddQuadrupoleLine I g) := by
  let T := 2 * I.center
  let u := oddQuadrupoleCutProfile T g
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hleft {r : ℝ} (hr : r ≤ I.A) : u r = 0 := by
    rw [show u r = _ from oddQuadrupoleCutProfile_left I hg.continuous hs hr, hMoment, mul_zero]
  have he : oddQuadrupoleLine I g = u := by
    funext r
    change (Ioc 0 T).indicator u r = u r
    by_cases hr : r ∈ Ioc 0 T
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr]
      by_cases hr₀ : r ≤ 0
      · exact (hleft (hr₀.trans hA.le)).symm
      · have ht : T < r := lt_of_not_ge fun h => hr ⟨lt_of_not_ge hr₀, h⟩
        exact (oddQuadrupoleCutProfile_right I hs (hB.trans ht).le).symm
  rw [he]
  refine ⟨oddQuadrupoleCutProfile_smooth I hg hs, HasCompactSupport.intro (isCompact_Icc (a := I.A) (b := I.B)) ?_⟩
  intro r hr
  by_cases h : I.A ≤ r
  · exact oddQuadrupoleCutProfile_right I hs (le_of_not_ge fun hb => hr ⟨h,hb⟩)
  · exact hleft (le_of_not_ge h)

private theorem oddQuadrupoleCutProfile_tipDerivs (I : Band) {g : ℝ → ℝ}
    (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let u := oddQuadrupoleCutProfile (2 * I.center) g
    u 0 = 0 ∧ deriv u 0 = 0 ∧ deriv (deriv u) 0 = -8 * oddQuadrupoleTipMoment I g := by
  let u := oddQuadrupoleCutProfile (2 * I.center) g
  let M := oddQuadrupoleTipMoment I g
  let P (r : ℝ) := (-4 * M) * r^2
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have he : u =ᶠ[𝓝 (0 : ℝ)] P := by
    filter_upwards [Iio_mem_nhds hA] with r hr
    rw [show u r = _ from oddQuadrupoleCutProfile_left I hg hs hr.le]
    dsimp only [P, M]
    ring
  have hp : deriv P = fun r => (-8 * M) * r := by
    funext r
    have hd := ((hasDerivAt_id' r).pow 2).const_mul (-4 * M)
    change HasDerivAt P _ r at hd
    rw [hd.deriv]
    ring
  change u 0 = 0 ∧ deriv u 0 = 0 ∧ deriv (deriv u) 0 = -8 * M
  rw [he.eq_of_nhds, he.deriv_eq, he.deriv.deriv_eq, hp]
  refine ⟨by simp [P], by simp, ?_⟩
  simpa only [mul_one] using (((hasDerivAt_id' (0 : ℝ)).const_mul (-8 * M)).deriv)

theorem oddQuadrupoleLine_tip_limit (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Tendsto (fun ξ : ℝ => (Complex.I * (ξ : ℂ))^3 * transform1 (oddQuadrupoleLine I g) ξ)
      atTop (𝓝 ((-8 * (oddQuadrupoleTipMoment I g : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ))) := by
  let T := 2 * I.center
  let u := oddQuadrupoleCutProfile T g
  let D : ℂ := Real.sqrt (2 * Real.pi)
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hu : ContDiff ℝ ∞ u := oddQuadrupoleCutProfile_smooth I hg hs
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hu'' := (contDiff_infty_iff_deriv.mp hu').2
  have hu''' := (contDiff_infty_iff_deriv.mp hu'').2
  have hR : u =ᶠ[𝓝 T] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hB] with r hr
    exact oddQuadrupoleCutProfile_right I hs hr.le
  have huT : u T = 0 := hR.eq_of_nhds
  have hu'T : deriv u T = 0 := hR.deriv_eq.trans (deriv_const _ _)
  have hu''T : deriv (deriv u) T = 0 := by rw [hR.deriv.deriv_eq, deriv_const', deriv_const]
  obtain ⟨hu₀, hu'₀, hu''₀⟩ := oddQuadrupoleCutProfile_tipDerivs I hg.continuous hs
  have hCast : ((deriv (deriv u) 0 : ℝ) : ℂ) = -8 * (oddQuadrupoleTipMoment I g : ℂ) := by
    exact_mod_cast hu''₀
  have he (ξ : ℝ) : (Complex.I * (ξ : ℂ))^3 * transform1 (oddQuadrupoleLine I g) ξ =
      (-8 * (oddQuadrupoleTipMoment I g : ℂ)) / D +
        transform1 (cutConeLine T (deriv (deriv (deriv u)))) ξ := by
    have h₁ := cutConeLine_fourier_deriv hT (hu.of_le (by simp)) huT ξ
    have h₂ := cutConeLine_fourier_deriv hT (hu'.of_le (by simp)) hu'T ξ
    have h₃ := cutConeLine_fourier_deriv hT (hu''.of_le (by simp)) hu''T ξ
    rw [show u 0 = 0 from hu₀] at h₁
    rw [show deriv u 0 = 0 from hu'₀] at h₂
    simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_add] at h₁ h₂
    rw [h₁] at h₂
    rw [hCast, h₂] at h₃
    have hL : transform1 (oddQuadrupoleLine I g) = transform1 (cutConeLine T u) := rfl
    rw [hL, h₃]
    change _ = (-8 * (oddQuadrupoleTipMoment I g : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ) + _
    ring
  simp_rw [he]
  simpa only [add_zero] using tendsto_const_nhds.add
    (transform1_atTop_zero (cutConeLine_integrable T hu'''.continuous).1)

theorem oddQuadrupole_tipMoment_zero_of_secondWeight (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hX : X 2 (toEnergy c (oddQuadrupoleAmplitude c H I j g))) :
    oddQuadrupoleTipMoment I g = 0 := by
  let C : ℂ := (-8 * (oddQuadrupoleTipMoment I g : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ)
  let F := transform1 (oddQuadrupoleLine I g)
  let R := weightedDipoleRadial c I F 2
  have ht : Tendsto (fun r : ℝ => ‖(Complex.I * ((2*r : ℝ) : ℂ))^3 * F (2*r)‖) atTop (𝓝 ‖C‖) :=
    ((oddQuadrupoleLine_tip_limit I hg hs).comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id)).norm
  by_contra hM
  have hC : C ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr hM)) (Complex.ofReal_ne_zero.mpr (by positivity))
  have hP : 0 < ‖C‖ := norm_pos_iff.mpr hC
  let K : ℝ := (‖C‖ / 2)^2 * 8 / ((2 : ℝ)^3)^2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ht.eventually (Ioi_mem_nhds (half_lt_self hP)))
  let S := max L 1
  have hS : 0 < S := zero_lt_one.trans_le (le_max_right _ _)
  unfold X at hX
  rw [weightedOddQuadrupoleRadial_eq] at hX
  have hI := ((oddQuadrupoleLift_radial_norm H j hX).1).mono_set
    (show Ioi S ⊆ Ioi 0 from fun _ hr => hS.trans hr)
  have hConstant : IntegrableOn (fun _ : ℝ => K) (Ioi S) := by
    apply hI.mono' stronglyMeasurable_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hS.trans hr
    have hd : ‖C‖ / 2 < ‖(Complex.I * ((2*r : ℝ) : ℂ))^3 * F (2*r)‖ :=
      hL r ((le_max_left L 1).trans hr.le)
    have hnorm : ‖Complex.I * ((2*r : ℝ) : ℂ)‖ = 2*r := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hD : (‖C‖ / 2)^2 ≤ ((2 * r)^3)^2 * ‖F (2*r)‖^2 := by
      rw [norm_mul, norm_pow, hnorm] at hd
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : 0 ≤ ‖C‖ / 2) hd.le 2
    change ‖K‖ ≤ r^2 * ‖weightedDipoleRadial c I F 2 r‖^2
    rw [Real.norm_of_nonneg hK.le, weightedDipoleRadial_normSq c I F 2 hp]
    calc
      K ≤ (((2*r)^3)^2 * ‖F (2*r)‖^2) * 8 / ((2 : ℝ)^3)^2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by norm_num)) (by norm_num)
      _ = r^2 * ((r^2)^2 * (8 * ‖F (2*r)‖^2)) := by ring
      _ ≤ _ := by gcongr; linarith
  rcases (integrableOn_const_iff (C := K)).mp hConstant with h | h
  · exact hK.ne' (enorm_eq_zero.mp h)
  · rw [Real.volume_Ioi] at h
    exact (lt_irrefl _ h).elim

theorem oddQuadrupoleAmplitude_smoothEnergy_of_tipMoment_zero (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hMoment : oddQuadrupoleTipMoment I g = 0) :
    SmoothEnergy (toEnergy c (oddQuadrupoleAmplitude c H I j g)) := by
  obtain ⟨hc,hK⟩ := oddQuadrupoleLine_smoothCompact_of_tipMoment_zero hg hs hMoment
  obtain ⟨F,hF⟩ := transform1_schwartz hc hK
  intro m
  unfold X
  rw [weightedOddQuadrupoleRadial_eq, ← hF]
  exact oddQuadrupoleLift_amplitude H j (weightedDipoleRadial_measurable c I F.continuous.measurable m)
    (schwartz_dipole_radial c I F m)

/-- Frozen geometric admission on an odd quadrupole is equivalent to
the vanishing of the single inverse-cube tip moment. -/
theorem oddQuadrupoleInverse_admitted_iff_tipMoment_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.Admitted (oddQuadrupoleProfile j g) ↔ oddQuadrupoleTipMoment I g = 0 := by
  have hEq (m : ℕ) :
      xWeight m (toEnergy c (B.test (oddQuadrupoleProfile j g))) =ᵐ[volume]
        xWeight m (toEnergy c (oddQuadrupoleAmplitude c H I j g)) :=
    (oddQuadrupoleAmplitude_inverse_eq B j hg hs).mono
      fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  have hTransfer {F G : Amp} (hFG : F =ᵐ[volume] G) (hF : Amplitude F) : Amplitude G :=
    ⟨fun a => (hF.1 a).ae_eq (hFG.fun_comp fun v => v a),
      (hF.2.and hFG).mono fun k ⟨hk,he⟩ => he ▸ hk⟩
  constructor
  · intro h
    exact oddQuadrupole_tipMoment_zero_of_secondWeight c H I j hg hs (hTransfer (hEq 2) (h.2 2))
  · intro h
    have hE := oddQuadrupoleAmplitude_smoothEnergy_of_tipMoment_zero c H I j hg hs h
    exact ⟨smoothList_oddQuadrupoleProfile j hg hs, fun m => hTransfer (hEq m).symm (hE m)⟩

end QG.Scalar.Laboratory
