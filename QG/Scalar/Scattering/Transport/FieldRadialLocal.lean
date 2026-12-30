import QG.Scalar.Scattering.Radial.RadialFreeLimit
import QG.Scalar.Scattering.Radial.RadialProduct
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! The strong radial conjugation limit on a smooth log-mass packet
supported in an interval where the phase energy has nonzero slope. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass
open private phaseProduct normBound_continuousOn_Icc from QG.Scalar.Scattering.Radial.RadialNonstationary
open private radialFreeL2_error_sq radialMultiplier_neg uniform_cis_conj_radial
  from QG.Scalar.Scattering.Radial.RadialFreeLimit

private def localRadialColumn (E : ℝ → ℝ) (f : ℝ → ℂ) (t y : ℝ) : ℂ :=
  cis (-(t * E y)) * f y

private theorem smooth_localRadialColumn {n : ℕ∞ω} {E : ℝ → ℝ}
    (hE : ContDiff ℝ n E) (t : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (localRadialColumn E f t) := by
  unfold localRadialColumn cis
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hE).neg))).cexp.mul hf

private theorem compact_localRadialColumn (E : ℝ → ℝ) (t : ℝ) {a b : ℝ}
    {f : ℝ → ℂ} (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    HasCompactSupport (localRadialColumn E f t) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
  intro y hy
  by_contra hn
  exact hy (by simp [localRadialColumn, hfs y (fun h => hn (Ioo_subset_Icc_self h))])

private def localRadialSchwartz {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (t : ℝ) {a b : ℝ}
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0) : 𝓢(ℝ, ℂ) :=
  (compact_localRadialColumn E t hfs).toSchwartzMap (smooth_localRadialColumn hE t hf)

private theorem localRadialColumn_fourier_nonstationary {E : ℝ → ℝ}
    (hE : ContDiff ℝ 2 E) {a b : ℝ} (hab : a < b)
    (hdp : ∀ y ∈ Icc a b, 0 < deriv E y) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ξ : ℝ, 0 < t → 0 ≤ ξ →
      ‖𝓕 (localRadialColumn E f t) ξ‖ ≤ C / (t + ξ) := by
  let d := deriv E
  let d' := deriv d
  have hd : ContDiff ℝ 1 d := hE.deriv'
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hd.continuous.continuousOn
  obtain ⟨z', hz', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hd.continuous_deriv_one.abs.continuousOn
  obtain ⟨A, hA, hAb⟩ := normBound_continuousOn_Icc hab.le hf.continuous.continuousOn
  obtain ⟨B, hB, hBb⟩ := normBound_continuousOn_Icc hab.le hf.continuous_deriv_one.continuousOn
  let C := (b - a) * (B + A * |d' z'| / d z)
  let l := min (d z) (2 * Real.pi)
  have hl : 0 < l := lt_min (hdp z hz) (by positivity)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (sub_nonneg.mpr hab.le)
      (add_nonneg hB (div_nonneg (mul_nonneg hA (abs_nonneg _)) (hdp z hz).le))
  refine ⟨C / l, div_nonneg hC hl.le, fun t ξ ht hξ => ?_⟩
  have hη : 0 ≤ 2 * Real.pi * ξ := by positivity
  have hbound := radial_nonstationary_bound hab (hdp z hz) hA hB (abs_nonneg (d' z'))
    (fun y _ => ((hf.differentiable (by norm_num)) y).hasDerivAt)
    (fun y _ => ((hE.differentiable (by norm_num)) y).hasDerivAt)
    (fun y _ => ((hd.differentiable (by norm_num)) y).hasDerivAt)
    hf.continuous_deriv_one.continuousOn hd.continuous_deriv_one.continuousOn
    (fun y hy => hmin hy) (fun y hy => ⟨hAb y hy, hBb y hy, hmax hy⟩)
    (hfs a fun hy => lt_irrefl a hy.1) (hfs b fun hy => lt_irrefl b hy.2) ht hη
  have hphase : 𝓕 (localRadialColumn E f t) ξ =
      ∫ y, cis (-(t * E y) - (2 * Real.pi * ξ) * y) * f y := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [localRadialColumn, smul_eq_mul, show -2 * Real.pi * y * ξ = -((2 * Real.pi * ξ) * y) by ring,
      ← show cis (-((2 * Real.pi * ξ) * y)) =
        Complex.exp ((↑(-((2 * Real.pi * ξ) * y)) : ℂ) * Complex.I) from by rw [cis, mul_comm Complex.I],
      ← mul_assoc, ← phaseProduct]
    congr 2
    ring
  let g := fun y => cis (-(t * E y) - (2 * Real.pi * ξ) * y) * f y
  have hInd : (Ioc a b).indicator g = g := by
    ext y
    by_cases hy : y ∈ Ioc a b
    · exact indicator_of_mem hy g
    · rw [indicator_of_notMem hy]
      change 0 = _ * f y
      rw [hfs _ (fun h => hy ⟨h.1, h.2.le⟩), mul_zero]
  rw [hphase, show (fun y => cis (-(t * E y) - (2 * Real.pi * ξ) * y) * f y) = g from rfl,
    ← hInd, integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le hab.le]
  refine hbound.trans ?_
  rw [mul_div_assoc, div_div]
  have hden : l * (t + ξ) ≤ t * d z + 2 * Real.pi * ξ := by
    rw [mul_add]
    exact add_le_add (by rw [mul_comm l t]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hξ)
  calc
    _ = C / (t * d z + 2 * Real.pi * ξ) := by dsimp only [C]; rw [mul_div_assoc, mul_div_assoc A]
    _ ≤ _ := div_le_div_of_nonneg_left hC (mul_pos hl (add_pos_of_pos_of_nonneg ht hξ)) hden

private theorem localRadialColumn_fourier_wrong_tail {E : ℝ → ℝ}
    (hE : ContDiff ℝ 2 E) {a b : ℝ} (hab : a < b)
    (hdp : ∀ y ∈ Icc a b, 0 < deriv E y) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > (0 : ℝ),
      (∫ ξ in Ioi R, ‖𝓕 (localRadialColumn E f t) ξ‖ ^ 2) ≤ C / t := by
  let g := fun y => cis (-(2 * Real.pi * R * y)) * f y
  have hg : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ 1 (fun y : ℝ => -(2 * Real.pi * R * y)) := by fun_prop
    unfold g cis
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp).mul hf
  have hgs : ∀ y ∉ Ioo a b, g y = 0 := fun y hy => by simp [g, hfs y hy]
  obtain ⟨C, hC, hc⟩ := localRadialColumn_fourier_nonstationary hE hab hdp hg hgs
  have hshift (t ξ : ℝ) : 𝓕 (localRadialColumn E f t) ξ =
      𝓕 (localRadialColumn E g t) (ξ - R) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, localRadialColumn, g, smul_eq_mul]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hcis (s : ℝ) : Complex.exp ((s : ℂ) * Complex.I) = cis s := by rw [cis, mul_comm]
    simp only [hcis]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← phaseProduct, ← phaseProduct, ← phaseProduct]
    congr 2
    ring
  refine ⟨C^2, sq_nonneg _, fun t ht => ?_⟩
  have hcomp (x : ℝ) : HasDerivAt (fun y => y - R + t) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const R).add_const t
  have hinj : Function.Injective (fun y : ℝ => y - R + t) := by intro a b h; linarith
  have himg : (fun y : ℝ => y - R + t) '' Ioi R = Ioi t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change R < x at hx
      change t < x - R + t
      linarith
    · intro hy
      refine ⟨y + R - t, ?_, by ring⟩
      change t < y at hy
      change R < y + R - t
      linarith
  have hrpow (x : ℝ) : x ^ (-2 : ℝ) = (x^2)⁻¹ := by
    exact Real.rpow_neg_natCast x 2
  have hI : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi t) := by
    simpa only [hrpow] using (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ht)
  have hcompI : IntegrableOn (fun ξ => ((ξ - R + t)^2)⁻¹) (Ioi R) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := R))
      (fun x _ => (hcomp x).hasDerivWithinAt) hinj.injOn (fun x : ℝ => (x^2)⁻¹))
    rw [himg] at h
    simpa only [abs_one, one_smul] using h.mp hI
  have hcompVal : (∫ ξ in Ioi R, ((ξ - R + t)^2)⁻¹) = t⁻¹ := by
    have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := R))
      (fun x _ => (hcomp x).hasDerivWithinAt) hinj.injOn (fun x : ℝ => (x^2)⁻¹)
    have hv : (∫ x in Ioi t, (x^2)⁻¹) = t⁻¹ := by
      calc
        _ = ∫ x in Ioi t, x ^ (-2 : ℝ) :=
          integral_congr_ae (Eventually.of_forall fun x => (hrpow x).symm)
        _ = _ := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) ht]
          norm_num [Real.rpow_neg_one]
    rw [himg, hv] at h
    simpa only [abs_one, one_smul] using h.symm
  have hpt (ξ : ℝ) (hξ : ξ ∈ Ioi R) :
      ‖𝓕 (localRadialColumn E f t) ξ‖ ^ 2 ≤ C^2 * ((ξ - R + t)^2)⁻¹ := by
    have hξ' : 0 ≤ ξ - R := sub_nonneg.mpr (show R < ξ from hξ).le
    rw [hshift]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hc t (ξ - R) ht hξ') 2).trans_eq
      (by rw [div_pow, div_eq_mul_inv, add_comm t])
  have hF : Continuous (𝓕 (localRadialColumn E f t)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr
      ((smooth_localRadialColumn (hE.of_le (by norm_num)) t hf).continuous.integrable_of_hasCompactSupport
        (compact_localRadialColumn E t hfs)))]
    exact BoundedContinuousFunction.continuous _
  have hmaj : IntegrableOn (fun ξ => C^2 * ((ξ - R + t)^2)⁻¹) (Ioi R) := hcompI.const_mul _
  have hfi : IntegrableOn (fun ξ => ‖𝓕 (localRadialColumn E f t) ξ‖ ^ 2) (Ioi R) := by
    refine hmaj.mono' (hF.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ξ hξ
  refine (setIntegral_mono_on hfi hmaj measurableSet_Ioi hpt).trans_eq ?_
  rw [integral_const_mul, hcompVal, div_eq_mul_inv]

private theorem localRadial_atTop (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    {a b : ℝ} (hab : a < b) (hdp : ∀ y ∈ Icc a b, 0 < deriv E y)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      let g := (localRadialSchwartz hE t hf hfs).toLp 2 volume
      ‖radialFourierOperator ϑ w g - Complex.I • g‖ < ε := by
  let g := fun t => localRadialSchwartz hE t hf hfs
  let K := radialMultiplierBound ϑ + 1
  let L := ∫ y, ‖f y‖ ^ 2
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := add_nonneg (radialMultiplierBound_nonneg ϑ) zero_le_one
  have hc (ξ : ℝ) : ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ K := by
    have hh := norm_sub_le (radialMultiplier ϑ w ξ) Complex.I
    rw [Complex.norm_I] at hh
    exact hh.trans (add_le_add (norm_radialMultiplier_le ϑ w ξ) le_rfl)
  let δ := ε / (2 * Real.sqrt (L + 1))
  have hs : 0 < Real.sqrt (L + 1) := Real.sqrt_pos.mpr (by positivity)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hs)
  have hsmall : ∀ᶠ ξ : ℝ in atBot, ‖radialMultiplier ϑ w ξ - Complex.I‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (tendsto_radialMultiplier_atBot ϑ hw).eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨R, hR⟩ := eventually_atBot.mp hsmall
  obtain ⟨C, hC, htail⟩ := localRadialColumn_fourier_wrong_tail (hE.of_le (by simp)) hab hdp
    (hf.of_le (by simp)) hfs R
  refine eventually_atTop.mpr ⟨2 + K^2 * C / (ε^2 / 2), fun t ht => ?_⟩
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  change ‖radialFourierOperator ϑ w ((g t).toLp 2 volume) - Complex.I • (g t).toLp 2 volume‖ < ε
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [radialFreeL2_error_sq]
  let F : 𝓢(ℝ, ℂ) := 𝓕 (g t)
  let e := fun ξ => ‖radialMultiplier ϑ w ξ - Complex.I‖ ^ 2 * ‖F ξ‖ ^ 2
  have hFi : Integrable (fun ξ => ‖F ξ‖ ^ 2) := (F.memLp 2 volume).integrable_norm_pow (by norm_num)
  have hei : Integrable e := by
    refine (hFi.const_mul (K^2)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((((continuous_radialMultiplier ϑ w).sub continuous_const).norm.pow 2).mul
        (F.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc ξ) 2) (sq_nonneg _)
  have hmass : (∫ ξ, ‖F ξ‖ ^ 2) = L := by
    unfold F
    rw [SchwartzMap.integral_norm_sq_fourier]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      change ‖localRadialColumn E f t y‖ ^ 2 = _
      rw [localRadialColumn, norm_mul, show ‖cis (-(t * E y))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, one_mul])
  have hlow : (∫ ξ in Iic R, e ξ) ≤ δ^2 * L := by
    have hbound := setIntegral_mono_on hei.integrableOn (hFi.const_mul (δ^2)).integrableOn
      measurableSet_Iic (fun ξ hξ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hR ξ hξ).le 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hbound
    have hle : (∫ ξ in Iic R, ‖F ξ‖ ^ 2) ≤ L := by
      rw [← hmass]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)
    exact hbound.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hhigh : (∫ ξ in Ioi R, e ξ) ≤ K^2 * (C / t) := by
    have hbound := setIntegral_mono_on hei.integrableOn (hFi.const_mul (K^2)).integrableOn
      (measurableSet_Ioi (a := R)) (fun ξ _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc ξ) 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hbound
    have hh : (∫ ξ in Ioi R, ‖F ξ‖ ^ 2) ≤ C / t := by
      change (∫ ξ in Ioi R, ‖𝓕 (g t : ℝ → ℂ) ξ‖ ^ 2) ≤ _
      exact htail t ht₀
    exact hbound.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  change (∫ ξ, e ξ) < ε^2
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := R),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hei.integrableOn hei.integrableOn]
  have hd : δ^2 * L ≤ ε^2 / 4 := by
    dsimp [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hden : 0 < (2 : ℝ)^2 * (L + 1) := by positivity
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ε]
  have hh : K^2 * (C / t) < ε^2 / 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ ht₀).mpr
    have hε₂ : 0 < ε^2 / 2 := by positivity
    have := (div_lt_iff₀ hε₂).mp (show K^2 * C / (ε^2 / 2) < t by linarith)
    simpa only [mul_comm] using this
  linarith [sq_pos_of_pos hε]

private theorem fourier_localRadial_conj (E : ℝ → ℝ) (f : ℝ → ℂ) (t ξ : ℝ) :
    𝓕 (localRadialColumn E f t) ξ =
      conj (𝓕 (localRadialColumn E (fun y => conj (f y)) (-t)) (-ξ)) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, localRadialColumn, smul_eq_mul]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hcis (s : ℝ) : Complex.exp ((s : ℂ) * Complex.I) = cis s := by rw [cis, mul_comm]
  have hstar (s : ℝ) : star (cis s) = cis (-s) := uniform_cis_conj_radial s
  simp only [hcis, map_mul, starRingEnd_apply, hstar, star_star]
  congr 3 <;> ring

private theorem localRadial_atBot (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    {a b : ℝ} (hab : a < b) (hdp : ∀ y ∈ Icc a b, 0 < deriv E y)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atBot,
      let g := (localRadialSchwartz hE t hf hfs).toLp 2 volume
      ‖radialFourierOperator ϑ w g - (-Complex.I) • g‖ < ε := by
  have hf' : ContDiff ℝ ∞ (fun y => conj (f y)) := Complex.conjCLE.contDiff.comp hf
  have hfs' : ∀ y ∉ Ioo a b, conj (f y) = 0 := fun y hy => by rw [hfs y hy, map_zero]
  have hplus := (tendsto_neg_atBot_atTop (G := ℝ)).eventually
    (localRadial_atTop ϑ hw hE hab hdp hf' hfs' hε)
  filter_upwards [hplus] with t ht
  refine (lt_of_eq_of_lt ?_ ht)
  symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let F := localRadialSchwartz hE t hf hfs
  let G := localRadialSchwartz hE (-t) hf' hfs'
  change ‖radialFourierOperator ϑ w (G.toLp 2 volume) - Complex.I • G.toLp 2 volume‖ ^ 2 =
    ‖radialFourierOperator ϑ w (F.toLp 2 volume) - (-Complex.I) • F.toLp 2 volume‖ ^ 2
  rw [radialFreeL2_error_sq, radialFreeL2_error_sq]
  rw [← integral_neg_eq_self (μ := (volume : Measure ℝ))]
  apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  rw [radialMultiplier_neg]
  have hs : -radialMultiplier ϑ w ξ - Complex.I = -(radialMultiplier ϑ w ξ - -Complex.I) := by ring
  rw [hs, norm_neg]
  congr 2
  change ‖𝓕 (localRadialColumn E (fun y => conj (f y)) (-t)) (-ξ)‖ =
      ‖𝓕 (localRadialColumn E f t) ξ‖
  rw [fourier_localRadial_conj E f t ξ, Complex.norm_conj]

private theorem localRadial_conjugation_tendsto (ϑ : Cutoff) (w : ℝ)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) {a b : ℝ}
    (u : RadialScalarL2) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) (hu : (u : ℝ → ℂ) =ᵐ[volume] f)
    {l : Filter ℝ} {z : ℂ}
    (h : ∀ ε > 0, ∀ᶠ t : ℝ in l,
      let g := (localRadialSchwartz hE t hf hfs).toLp 2 volume
      ‖radialFourierOperator ϑ w g - z • g‖ < ε) :
    Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ)
        (hE.continuous.measurable.const_mul (-t))
      U.symm (radialFourierOperator ϑ w (U u))) l (𝓝 (z • u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε] with t ht
  let U := trialPhaseIsometry (volume : Measure ℝ) (hE.continuous.measurable.const_mul (-t))
  let g := (localRadialSchwartz hE t hf hfs).toLp 2 volume
  have hU : U u = g := by
    apply Lp.ext
    filter_upwards [trialPhaseIsometry_ae _ (hE.continuous.measurable.const_mul (-t)) u,
      (localRadialSchwartz hE t hf hfs).coeFn_toLp 2 volume, hu] with y hy hg huy
    rw [hy, hg, huy]
    change cis ((-t) * E y) * f y = cis (-(t * E y)) * f y
    rw [neg_mul]
  change dist (U.symm (radialFourierOperator ϑ w (U u))) (z • u) < ε
  calc
    _ = dist (U (U.symm (radialFourierOperator ϑ w (U u)))) (U (z • u)) :=
      (U.isometry.dist_eq _ _).symm
    _ = ‖radialFourierOperator ϑ w g - z • g‖ := by
      rw [U.apply_symm_apply, map_smul, hU, dist_eq_norm]
    _ < ε := ht

private theorem localRadial_positive (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (out : Bool) {a b : ℝ} (hab : a < b)
    (hdp : ∀ y ∈ Icc a b, 0 < deriv E y)
    (u : RadialScalarL2) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) (hu : (u : ℝ → ℂ) =ᵐ[volume] f) :
    ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ)
        (hE.continuous.measurable.const_mul (-t))
      U.symm (radialFourierOperator ϑ w (U u))) (times out) (𝓝 v) := by
  cases out with
  | false =>
    exact ⟨(-Complex.I) • u, localRadial_conjugation_tendsto ϑ w hE u hf hfs hu
      (fun _ hε => localRadial_atBot ϑ hw hE hab hdp hf hfs hε)⟩
  | true =>
    exact ⟨Complex.I • u, localRadial_conjugation_tendsto ϑ w hE u hf hfs hu
      (fun _ hε => localRadial_atTop ϑ hw hE hab hdp hf hfs hε)⟩

/-- At fixed positive width the conjugated radial operator has a strong
limit on each smooth scalar packet supported in a nonstationary interval,
in either time direction. -/
theorem fieldRadialLocal
    (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (out : Bool)
    {a b : ℝ} (hab : a < b)
    (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0)
    (u : RadialScalarL2) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f) :
    ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ)
        (hE.continuous.measurable.const_mul (-t))
      U.symm (radialFourierOperator ϑ w (U u))) (times out) (𝓝 v) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hc : Continuous (deriv E) := (hE.of_le (by simp : 1 ≤ ∞)).continuous_deriv_one
  rcases lt_or_gt_of_ne (hder a ha) with hneg | hpos
  · have hd : ∀ y ∈ Icc a b, 0 < deriv (-E) y := by
      intro y hy
      rw [deriv.neg]
      refine neg_pos.mpr (lt_of_not_ge fun hy₀ => ?_)
      obtain ⟨z, hz, hz₀⟩ := isPreconnected_Icc.intermediate_value ha hy hc.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv E a) (deriv E y) from ⟨hneg.le, hy₀⟩)
      exact hder z hz hz₀
    obtain ⟨v, hv⟩ := localRadial_positive ϑ hw hE.neg (!out) hab hd u hf hs hu
    have htime : Tendsto (fun t : ℝ => -t) (times out) (times (!out)) := by
      cases out
      · exact tendsto_neg_atBot_atTop
      · exact tendsto_neg_atTop_atBot
    refine ⟨v, (hv.comp htime).congr (fun t => ?_)⟩
    have hphase (φ ψ : ℝ → ℝ) (he : φ = ψ) (hφ : Measurable φ) (hψ : Measurable ψ) :
        trialPhaseIsometry (volume : Measure ℝ) hφ = trialPhaseIsometry volume hψ := by
      subst ψ
      rfl
    have hU := hphase _ _ (show (fun y => -(-t) * (-E) y) = (fun y => -t * E y) by
      funext y
      change -(-t) * -E y = -t * E y
      ring)
      (hE.neg.continuous.measurable.const_mul (-(-t))) (hE.continuous.measurable.const_mul (-t))
    dsimp only [Function.comp_apply]
    rw [hU]
  · have hd : ∀ y ∈ Icc a b, 0 < deriv E y := by
      intro y hy
      refine lt_of_not_ge fun hy₀ => ?_
      obtain ⟨z, hz, hz₀⟩ := isPreconnected_Icc.intermediate_value hy ha hc.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv E y) (deriv E a) from ⟨hy₀, hpos.le⟩)
      exact hder z hz hz₀
    exact localRadial_positive ϑ hw hE out hab hd u hf hs hu

end QG.Scalar.Scattering
