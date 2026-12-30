import QG.Scalar.Scattering.Radial.RadialMultiplier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A nonstationary phase estimate for the free radial evolution. A single
integration by parts gives a square-integrable wrong-frequency tail. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private theorem hasDerivAt_cis_radial {φ : ℝ → ℝ} {q y : ℝ}
    (hφ : HasDerivAt φ q y) :
    HasDerivAt (fun z => cis (φ z)) (cis (φ y) * (Complex.I * (q : ℂ))) y := by
  have h := (hφ.ofReal_comp.const_mul Complex.I).cexp
  simpa only [Complex.ofRealCLM_apply, cis, mul_comm] using h

/-- Uniform wrong-frequency estimate on a compact radial interval. The
positive lower derivative and the pointwise bounds are included explicitly
so the constants can be used on compact families of spatial momenta. -/
theorem radial_nonstationary_bound {a b m F₀ F₁ M : ℝ} {f f' : ℝ → ℂ}
    {E d d' : ℝ → ℝ} (hab : a < b) (hm : 0 < m) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁)
    (hM : 0 ≤ M)
    (hf : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y)
    (hE : ∀ y ∈ Icc a b, HasDerivAt E (d y) y)
    (hd : ∀ y ∈ Icc a b, HasDerivAt d (d' y) y)
    (hf' : ContinuousOn f' (Icc a b)) (hd' : ContinuousOn d' (Icc a b))
    (hml : ∀ y ∈ Icc a b, m ≤ d y)
    (hfb : ∀ y ∈ Icc a b, ‖f y‖ ≤ F₀ ∧ ‖f' y‖ ≤ F₁ ∧ |d' y| ≤ M)
    (ha : f a = 0) (hb : f b = 0) {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ‖∫ y in a..b, cis (-(t * E y) - η * y) * f y‖ ≤
      (b - a) * ((F₁ + F₀ * M / m) / (t * m + η)) := by
  let P (y : ℝ) := cis (-(t * E y) - η * y)
  let D (y : ℝ) := t * d y + η
  let Q (y : ℝ) := f y / (D y : ℂ) * Complex.I
  let Q' (y : ℝ) := ((f' y / (D y : ℂ)) -
    f y * (t * d' y : ℝ) / (D y : ℂ) ^ 2) * Complex.I
  have hs : 0 < t * m + η := add_pos_of_pos_of_nonneg (mul_pos ht hm) hη
  have hD (y : ℝ) (hy : y ∈ Icc a b) : t * m + η ≤ D y :=
    add_le_add (mul_le_mul_of_nonneg_left (hml y hy) ht.le) le_rfl
  have hDp (y : ℝ) (hy : y ∈ Icc a b) : 0 < D y := hs.trans_le (hD y hy)
  have hP (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivAt P (P y * (Complex.I * (-(D y) : ℝ))) y := by
    have h := hasDerivAt_cis_radial (((hE y hy).const_mul t).neg.sub
      ((hasDerivAt_id y).const_mul η))
    convert h using 1
    · rfl
    · dsimp only [D, P, Pi.sub_apply, Pi.neg_apply, id_eq]
      push_cast
      ring
  have hQ (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt Q (Q' y) y := by
    have hC : HasDerivAt (fun z => (D z : ℂ)) (↑(t * d' y) : ℂ) y := by
      have h := (((hd y hy).const_mul t).add_const η).ofReal_comp
      simpa only [D, Complex.ofRealCLM_apply] using h
    have h := ((hf y hy).div hC (Complex.ofReal_ne_zero.mpr (hDp y hy).ne')).mul_const Complex.I
    convert h using 1
    unfold Q'
    field_simp [Complex.ofReal_ne_zero.mpr (hDp y hy).ne']
  have hprod (y : ℝ) (hy : y ∈ uIcc a b) :
      HasDerivAt (fun z => P z * Q z) (P y * f y + P y * Q' y) y := by
    rw [uIcc_of_le hab.le] at hy
    have h := (hP y hy).mul (hQ y hy)
    convert h using 1
    unfold Q
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hDp y hy).ne']
    rw [Complex.I_sq]
    ring
  have hctP : ContinuousOn P (Icc a b) := fun y hy => (hP y hy).continuousAt.continuousWithinAt
  have hctD : ContinuousOn (fun y => (D y : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (fun y hy => (hd y hy).continuousAt.continuousWithinAt) |>.add
        continuousOn_const)
  have hctf : ContinuousOn f (Icc a b) := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hctQ' : ContinuousOn Q' (Icc a b) := by
    unfold Q'
    have hn (y : ℝ) (hy : y ∈ Icc a b) : (D y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hDp y hy).ne'
    exact ((hf'.div hctD hn).sub ((hctf.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hd'))).div
      (hctD.pow 2) (fun y hy => pow_ne_zero _ (hn y hy)))).mul continuousOn_const
  have hI₁ : IntervalIntegrable (fun y => P y * f y) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hctP.mul hctf
  have hI₂ : IntervalIntegrable (fun y => P y * Q' y) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hctP.mul hctQ'
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hI₁.add hI₂)
  rw [intervalIntegral.integral_add hI₁ hI₂] at hzero
  have hends : P b * Q b - P a * Q a = 0 := by simp [Q, ha, hb]
  rw [hends] at hzero
  have he : (∫ y in a..b, P y * f y) = -(∫ y in a..b, P y * Q' y) := eq_neg_of_add_eq_zero_left hzero
  change ‖∫ y in a..b, P y * f y‖ ≤ _
  rw [he, norm_neg, ← abs_of_pos (sub_pos.mpr hab), mul_comm]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hy' : y ∈ Icc a b := by
    have hy'' := uIoc_subset_uIcc hy
    rwa [uIcc_of_le hab.le] at hy''
  obtain ⟨h₀, h₁, h₂⟩ := hfb y hy'
  have hdy : 0 < D y := hDp y hy'
  have htm : t * m ≤ D y := (le_add_of_nonneg_right hη).trans (hD y hy')
  have htD : t / D y ≤ 1 / m := by
    rw [div_le_div_iff₀ hdy hm, one_mul]
    exact htm
  have hp : ‖P y‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [norm_mul, hp, one_mul]
  dsimp only [Q']
  rw [norm_mul, Complex.norm_I, mul_one]
  apply (norm_sub_le _ _).trans
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real]
  rw [Real.norm_eq_abs (d' y), Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hdy.le]
  calc
    _ ≤ F₁ / D y + (F₀ * (t * M)) / (D y)^2 :=
      add_le_add (div_le_div_of_nonneg_right h₁ hdy.le)
        (div_le_div_of_nonneg_right (mul_le_mul h₀ (mul_le_mul_of_nonneg_left h₂ ht.le)
          (by positivity) hF₀) (sq_nonneg _))
    _ = (F₁ + F₀ * M * (t / D y)) / D y := by ring
    _ ≤ (F₁ + F₀ * M / m) / (t * m + η) := by
      have hnum : F₁ + F₀ * M * (t / D y) ≤ F₁ + F₀ * M / m := by
        have hn := add_le_add (le_refl F₁) (mul_le_mul_of_nonneg_left htD (mul_nonneg hF₀ hM))
        simpa only [mul_one_div] using hn
      exact (div_le_div_of_nonneg_right hnum hdy.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs (hD y hy'))

private theorem continuous_momentumAt_energy_twice (ϑ : Cutoff) (v : Space3) :
    ContDiff ℝ 2 (fun y => (momentumAt ϑ v y).1) := by
  have hm : ContDiff ℝ 2 (massAt ϑ) := by unfold massAt; fun_prop
  change ContDiff ℝ 2 (fun y => Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2))
  exact (contDiff_const.add (hm.pow 2)).sqrt (fun y =>
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_pos (massAt_pos ϑ y))).ne')

def freeRadialColumn (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) (t y : ℝ) : ℂ :=
  cis (-(t * (momentumAt ϑ v y).1)) * f y

private theorem phaseProduct (s u : ℝ) : cis (s + u) = cis s * cis u := by
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem normBound_continuousOn_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b, ‖f y‖ ≤ C := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.norm
  exact ⟨‖f z‖, norm_nonneg _, fun y hy => hmax hy⟩

/-- On every compact log-mass support the canonical free phase has an
inverse-linear Fourier bound on the wrong-frequency half-line. -/
theorem freeRadialColumn_fourier_nonstationary (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ξ : ℝ, 0 < t → 0 ≤ ξ →
      ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ≤ C / (t + ξ) := by
  let E := fun y => (momentumAt ϑ v y).1
  let d := deriv E
  let d' := deriv d
  have hE : ContDiff ℝ 2 E := continuous_momentumAt_energy_twice ϑ v
  have hd : ContDiff ℝ 1 d := hE.deriv'
  have hdp (y : ℝ) : 0 < d y := by
    rw [show d y = energyJacobian ϑ v y from (hasDerivAt_momentumAt_energy ϑ v y).deriv]
    exact energyJacobian_pos ϑ v y
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hd.continuous.continuousOn
  obtain ⟨z', hz', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    hd.continuous_deriv_one.abs.continuousOn
  obtain ⟨A, hA, hAb⟩ := normBound_continuousOn_Icc hab.le hf.continuous.continuousOn
  obtain ⟨B, hB, hBb⟩ := normBound_continuousOn_Icc hab.le hf.continuous_deriv_one.continuousOn
  let C := (b - a) * (B + A * |d' z'| / d z)
  let l := min (d z) (2 * Real.pi)
  have hl : 0 < l := lt_min (hdp z) (by positivity)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (sub_nonneg.mpr hab.le)
      (add_nonneg hB (div_nonneg (mul_nonneg hA (abs_nonneg _)) (hdp z).le))
  refine ⟨C / l, div_nonneg hC hl.le, fun t ξ ht hξ => ?_⟩
  have hη : 0 ≤ 2 * Real.pi * ξ := by positivity
  have hbound := radial_nonstationary_bound hab (hdp z) hA hB (abs_nonneg (d' z'))
    (fun y _ => ((hf.differentiable (by norm_num)) y).hasDerivAt)
    (fun y _ => ((hE.differentiable (by norm_num)) y).hasDerivAt)
    (fun y _ => ((hd.differentiable (by norm_num)) y).hasDerivAt)
    hf.continuous_deriv_one.continuousOn hd.continuous_deriv_one.continuousOn
    (fun y hy => hmin hy) (fun y hy => ⟨hAb y hy, hBb y hy, hmax hy⟩)
    (hfs a fun hy => lt_irrefl a hy.1) (hfs b fun hy => lt_irrefl b hy.2) ht hη
  have hphase : 𝓕 (freeRadialColumn ϑ v f t) ξ =
      ∫ y, cis (-(t * E y) - (2 * Real.pi * ξ) * y) * f y := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [freeRadialColumn, smul_eq_mul, show -2 * Real.pi * y * ξ = -((2 * Real.pi * ξ) * y) by ring,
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

/-- With any fixed frequency threshold, the nonstationary tail for the
physical free dispersion has squared Fourier mass bounded by \(C/t\). -/
theorem freeRadialColumn_fourier_wrong_tail (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > (0 : ℝ),
      (∫ ξ in Ioi R, ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ^ 2) ≤ C / t := by
  let g := fun y => cis (-(2 * Real.pi * R * y)) * f y
  have hg : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ 1 (fun y : ℝ => -(2 * Real.pi * R * y)) := by fun_prop
    unfold g cis
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp).mul hf
  have hgs : ∀ y ∉ Ioo a b, g y = 0 := fun y hy => by simp [g, hfs y hy]
  obtain ⟨C, hC, hc⟩ := freeRadialColumn_fourier_nonstationary ϑ v hab hg hgs
  have hshift (t ξ : ℝ) : 𝓕 (freeRadialColumn ϑ v f t) ξ =
      𝓕 (freeRadialColumn ϑ v g t) (ξ - R) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, freeRadialColumn, g, smul_eq_mul]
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
      ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ^ 2 ≤ C^2 * ((ξ - R + t)^2)⁻¹ := by
    have hξ' : 0 ≤ ξ - R := sub_nonneg.mpr (show R < ξ from hξ).le
    rw [hshift]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hc t (ξ - R) ht hξ') 2).trans_eq
      (by rw [div_pow, div_eq_mul_inv, add_comm t])
  have hF : Continuous (𝓕 (freeRadialColumn ϑ v f t)) := by
    have hcts : Continuous (freeRadialColumn ϑ v f t) := by
      unfold freeRadialColumn cis
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_momentumAt_energy_twice ϑ v).continuous).neg)))).mul
        hf.continuous
    have hs : HasCompactSupport (freeRadialColumn ϑ v f t) := by
      apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
      intro y hy
      by_contra hn
      apply hy
      simp [freeRadialColumn, hfs y (fun h => hn (Ioo_subset_Icc_self h))]
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr (hcts.integrable_of_hasCompactSupport hs))]
    exact BoundedContinuousFunction.continuous _
  have hmaj : IntegrableOn (fun ξ => C^2 * ((ξ - R + t)^2)⁻¹) (Ioi R) := hcompI.const_mul _
  have hfi : IntegrableOn (fun ξ => ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ^ 2) (Ioi R) := by
    refine hmaj.mono' (hF.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ξ hξ
  refine (setIntegral_mono_on hfi hmaj measurableSet_Ioi hpt).trans_eq ?_
  rw [integral_const_mul, hcompVal, div_eq_mul_inv]

end QG.Scalar.Scattering
