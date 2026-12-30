import QG.Scalar.Scattering.Radial.RadialIntegratedPrice

/-! The same moving-band signed price with a radial L¹ numerator. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

open private hasDerivAt_cis_radial continuous_momentumAt_energy_twice
  from QG.Scalar.Scattering.Radial.RadialNonstationary
open private fourier_freeRadialColumn_interval from QG.Scalar.Scattering.Radial.RadialMovingFourier
open private radialFreeL2_error_sq radialMultiplier_neg fourier_freeRadial_conj
  from QG.Scalar.Scattering.Radial.RadialFreeLimit
open private freeRadialSchwartz_norm_fourier from QG.Scalar.Scattering.Radial.RadialSignedPrice
open private radialBandProjection_fixed from QG.Scalar.Scattering.Radial.RadialBandCompression
open private freeRadialSchwartz_zero_sq from QG.Scalar.Scattering.Radial.RadialIntegratedPrice
open private radialBochner_norm_sq from QG.Scalar.Scattering.Radial.RadialProductFree

private theorem radial_nonstationary_l1_bound {a b m M : ℝ} {f f' : ℝ → ℂ}
    {E d d' : ℝ → ℝ} (hab : a < b) (hm : 0 < m)
    (hM : 0 ≤ M)
    (hf : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y)
    (hE : ∀ y ∈ Icc a b, HasDerivAt E (d y) y)
    (hd : ∀ y ∈ Icc a b, HasDerivAt d (d' y) y)
    (hf' : ContinuousOn f' (Icc a b)) (hd' : ContinuousOn d' (Icc a b))
    (hml : ∀ y ∈ Icc a b, m ≤ d y)
    (hfb : ∀ y ∈ Icc a b, |d' y| ≤ M)
    (ha : f a = 0) (hb : f b = 0) {t η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) :
    ‖∫ y in a..b, cis (-(t * E y) - η * y) * f y‖ ≤
      (∫ y in a..b, ‖f' y‖ + ‖f y‖ * M / m) / (t * m + η) := by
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
  rw [he, norm_neg, ← intervalIntegral.integral_div]
  refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
  apply intervalIntegral.integral_mono_on hab.le hI₂.norm
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact (hf'.norm.add ((hctf.norm.mul continuousOn_const).div_const _)).div_const _
  intro y hy'
  have h₂ := hfb y hy'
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
    _ ≤ ‖f' y‖ / D y + (‖f y‖ * (t * M)) / (D y)^2 :=
      add_le_add le_rfl
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₂ ht.le) (norm_nonneg _)) (sq_nonneg _))
    _ = (‖f' y‖ + ‖f y‖ * M * (t / D y)) / D y := by ring
    _ ≤ (‖f' y‖ + ‖f y‖ * M / m) / (t * m + η) := by
      have hnum : ‖f' y‖ + ‖f y‖ * M * (t / D y) ≤ ‖f' y‖ + ‖f y‖ * M / m := by
        have hn := add_le_add (le_refl ‖f' y‖) (mul_le_mul_of_nonneg_left htD
          (mul_nonneg (norm_nonneg (f y)) hM))
        simpa only [mul_one_div] using hn
      exact (div_le_div_of_nonneg_right hnum hdy.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs (hD y hy'))

/-- One integration by parts controls both the wrong half-axis and a strip
inside the correct half-axis whose width grows linearly in the date. -/
theorem freeRadialColumn_fourier_moving_l1_bound (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {t ξ : ℝ} (ht : 0 < t) (hξ : -(t*m)/(4*Real.pi) ≤ ξ) :
    ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ≤ (∫ y in a..b, ‖deriv f y‖ + ‖f y‖*M/(m/2)) / (t*m + 2*Real.pi*ξ) := by
  let E := fun y => (momentumAt ϑ v y).1
  let d := deriv E
  let E' := fun y => E y - (m/2)*y
  let D := fun y => d y - m/2
  let η := 2*Real.pi*ξ + t*(m/2)
  have hη : 0 ≤ η := by
    have h := (div_le_iff₀ (by positivity [Real.pi_pos] : 0 < 4*Real.pi)).mp hξ
    dsimp [η]
    linarith
  have hE : ContDiff ℝ 2 E := continuous_momentumAt_energy_twice ϑ v
  have hd : ContDiff ℝ 1 d := hE.deriv'
  have htilt (y : ℝ) : HasDerivAt E' (D y) y := by
    simpa only [id_eq, mul_one, Pi.sub_def, E', D, d] using ((hE.differentiable (by norm_num) y).hasDerivAt).sub
      ((hasDerivAt_id y).const_mul (m/2))
  have hD (y : ℝ) : HasDerivAt D (deriv d y) y :=
    ((hd.differentiable (by norm_num) y).hasDerivAt).sub_const _
  have he := radial_nonstationary_l1_bound hab (half_pos hm) hM
    (fun y _ => (hf.differentiable (by norm_num) y).hasDerivAt)
    (fun y _ => htilt y) (fun y _ => hD y) hf.continuous_deriv_one.continuousOn
    hd.continuous_deriv_one.continuousOn
    (fun y hy => by dsimp [D, d, E]; linarith [(hband y hy).1])
    (fun y hy => (hband y hy).2)
    (hfs a fun hy => lt_irrefl a hy.1) (hfs b fun hy => lt_irrefl b hy.2) ht hη
  rw [fourier_freeRadialColumn_interval ϑ v hab hfs]
  have hphase (y : ℝ) : -(t * E' y) - η*y = -(t * E y) - (2*Real.pi*ξ)*y := by
    simp only [E', η]
    ring
  simp_rw [hphase] at he
  convert he using 1
  dsimp [η]
  ring

/-- Explicit tail mass beyond the moving threshold, uniform on every
band with the supplied phase bounds and integrated radial amplitude and derivative. -/
theorem freeRadialColumn_fourier_moving_l1_tail (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    (∫ ξ in Ioi (-(t*m)/(4*Real.pi)), ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖^2) ≤
      ((∫ y in a..b, ‖deriv f y‖ + ‖f y‖*M/(m/2)))^2 / (t*m/2) := by
  let R := -(t*m)/(4*Real.pi)
  let q := t*m/2
  let N := (∫ y in a..b, ‖deriv f y‖ + ‖f y‖*M/(m/2))
  have hq : 0 < q := by positivity
  have hN : 0 ≤ N := intervalIntegral.integral_nonneg hab.le
    (fun _ _ => by positivity)
  have hden (ξ : ℝ) (hξ : ξ ∈ Ioi R) : q ≤ ξ-R+q ∧ ξ-R+q ≤ t*m+2*Real.pi*ξ := by
    have hξ' : 0 < ξ-R := sub_pos.mpr hξ
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hR : 2 * Real.pi * R = -q := by
      dsimp [R, q]
      field_simp [Real.pi_ne_zero]
      norm_num
    have he : t*m + 2*Real.pi*ξ = (2*Real.pi)*(ξ-R)+q := by dsimp [q] at hR ⊢; linarith
    rw [he]
    exact ⟨le_add_of_nonneg_left hξ'.le,
      add_le_add (le_mul_of_one_le_left hξ'.le hπ) le_rfl⟩
  have hcomp (x : ℝ) : HasDerivAt (fun y => y-R+q) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const R).add_const q
  have hinj : Function.Injective (fun y => y-R+q) := fun _ _ h => by linarith
  have himg : (fun y => y-R+q) '' Ioi R = Ioi q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change R < x at hx
      change q < x-R+q
      linarith
    · intro hy
      change q < y at hy
      refine ⟨y-q+R, ?_, by ring⟩
      change R < y-q+R
      linarith
  have hpow (x : ℝ) : (x^2)⁻¹ = x ^ (-2 : ℝ) := (Real.rpow_neg_natCast x 2).symm
  have hI : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi q) := by
    simpa only [hpow] using (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hq)
  have hcompI : IntegrableOn (fun ξ => ((ξ-R+q)^2)⁻¹) (Ioi R) := by
    have H := integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := R))
      (fun x _ => (hcomp x).hasDerivWithinAt) hinj.injOn (fun x : ℝ => (x^2)⁻¹)
    rw [himg] at H
    simpa only [abs_one, one_smul] using H.mp hI
  have hcompVal : (∫ ξ in Ioi R, ((ξ-R+q)^2)⁻¹) = q⁻¹ := by
    have H := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := R))
      (fun x _ => (hcomp x).hasDerivWithinAt) hinj.injOn (fun x : ℝ => (x^2)⁻¹)
    have hval : (∫ x in Ioi q, ((x^2)⁻¹)) = q⁻¹ := by
      simp_rw [hpow]
      rw [integral_Ioi_rpow_of_lt (by norm_num) hq]
      norm_num [Real.rpow_neg_one]
    rw [himg, hval] at H
    simpa only [abs_one, one_smul] using H.symm
  have hFi : Integrable (fun ξ => ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ^ 2) := by
    change Integrable (fun ξ => ‖(𝓕 (freeRadialSchwartz ϑ v t hf hfs) : 𝓢(ℝ, ℂ)) ξ‖ ^ 2)
    exact ((𝓕 (freeRadialSchwartz ϑ v t hf hfs) : 𝓢(ℝ, ℂ)).memLp 2 volume).integrable_norm_pow
      (by norm_num)
  have hl := setIntegral_mono_on hFi.integrableOn (hcompI.const_mul (N^2)) measurableSet_Ioi
    (fun ξ hξ => by
      have h := freeRadialColumn_fourier_moving_l1_bound ϑ v hab (hf.of_le (by simp)) hfs
        hm hM hband ht (le_of_lt hξ)
      have hξq := hq.trans_le (hden ξ hξ).1
      have hh := h.trans (div_le_div_of_nonneg_left hN hξq (hden ξ hξ).2)
      change ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ≤ N / (ξ-R+q) at hh
      rw [← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2)
  rw [integral_const_mul, hcompVal] at hl
  exact hl

private theorem radialPV_positive_l1_price (ϑ : Cutoff) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hmult : ∀ w ξ : ℝ, 0 < w → ξ < 0 → ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ C / (w*(-ξ))^(n+1))
    (v : Space3) {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
    ‖radialFourierOperator ϑ w g - Complex.I • g‖^2 ≤
      (C/(w*(t*m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖^2) +
      (radialMultiplierBound ϑ + 1)^2 * ((∫ y in a..b, ‖deriv f y‖ + ‖f y‖*M/(m/2))^2 / (t*m/2)) := by
  let g := freeRadialSchwartz ϑ v t hf hfs
  let F : 𝓢(ℝ, ℂ) := 𝓕 g
  let R := -(t*m)/(4*Real.pi)
  let L := C/(w*(t*m/(4*Real.pi)))^(n+1)
  let K := radialMultiplierBound ϑ + 1
  let e := fun ξ => ‖radialMultiplier ϑ w ξ - Complex.I‖ ^ 2 * ‖F ξ‖ ^ 2
  have hR : 0 < -R := by
    dsimp [R]
    rw [neg_div, neg_neg]
    positivity [Real.pi_pos]
  have hFi : Integrable (fun ξ => ‖F ξ‖ ^ 2) := (F.memLp 2 volume).integrable_norm_pow (by norm_num)
  have hK (ξ : ℝ) : ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ K :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_I]; exact add_le_add (norm_radialMultiplier_le ϑ w ξ) le_rfl)
  have hei : Integrable e := by
    refine (hFi.const_mul (K^2)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((((continuous_radialMultiplier ϑ w).sub continuous_const).norm.pow 2).mul
        (F.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2) (sq_nonneg _)
  have hlow : (∫ ξ in Iic R, e ξ) ≤ L^2 * (∫ y, ‖f y‖^2) := by
    have hb := setIntegral_mono_on hei.integrableOn (hFi.const_mul (L^2)).integrableOn
      (measurableSet_Iic (a := R)) (fun ξ hξ => ?_)
    · rw [integral_const_mul] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [← freeRadialSchwartz_norm_fourier ϑ v hf hfs t]
      exact setIntegral_le_integral hFi (Eventually.of_forall fun _ => sq_nonneg _)
    · have hξ' : ξ ≤ R := hξ
      have hneg : ξ < 0 := hξ'.trans_lt (neg_pos.mp hR)
      have hwR : 0 < w * (-R) := mul_pos hw hR
      have hwide : w * (-R) ≤ w * (-ξ) := mul_le_mul_of_nonneg_left (neg_le_neg hξ') hw.le
      have hMξ := (hmult _ _ hw hneg).trans
        (div_le_div_of_nonneg_left hC (pow_pos hwR _) (pow_le_pow_left₀ hwR.le hwide _))
      have hL : C / (w * -R)^(n+1) = L := by dsimp [L, R]; rw [neg_div, neg_neg]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL ▸ hMξ) 2) (sq_nonneg _)
  have hhigh : (∫ ξ in Ioi R, e ξ) ≤ K^2 * ((∫ y in a..b, ‖deriv f y‖ + ‖f y‖*M/(m/2))^2 / (t*m/2)) := by
    have hb := setIntegral_mono_on hei.integrableOn (hFi.const_mul (K^2)).integrableOn
      (measurableSet_Ioi (a := R)) (fun ξ _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2) (sq_nonneg ‖F ξ‖))
    rw [integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (freeRadialColumn_fourier_moving_l1_tail ϑ v hab hf hfs hm hM hband ht) (sq_nonneg _))
  change ‖radialFourierOperator ϑ w (g.toLp 2 volume) - Complex.I • g.toLp 2 volume‖^2 ≤ _
  rw [radialFreeL2_error_sq]
  change (∫ ξ, e ξ) ≤ _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := R),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hei.integrableOn hei.integrableOn]
  exact add_le_add hlow hhigh

/-- Uniform signed PV error on the actual Fourier multiplier, expressed in
terms of the mass and energy floors of the moving timelike band. The sign
is positive for future free conjugation and negative for past conjugation. -/
theorem radialPV_signed_moving_band_l1_price (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space3) {a b : ℝ} (_hab : a < b) {f : ℝ → ℂ}
      (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
      {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁),
      (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁) →
      ∀ w > (0 : ℝ), ∀ t ≠ (0 : ℝ),
      let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
      let m := m₀^2/E₁
      let sign := if 0 < t then Complex.I else -Complex.I
      ‖radialFourierOperator ϑ w g - sign • g‖ ^ 2 ≤
        (C/(w*(|t| * m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖ ^ 2) +
        (radialMultiplierBound ϑ + 1)^2 * ((∫ y in a..b, ‖deriv f y‖ + ‖f y‖*(2*E₁)/(m/2))^2 / (|t| * m/2)) := by
  obtain ⟨C, hC, hM⟩ := radialMultiplier_signed_decay ϑ n
  refine ⟨C, hC, ?_⟩
  intro v a b hab f hf hfs m₀ E₁ hm₀ hE₁ hband w hw t ht
  let m := m₀^2/E₁
  have hm : 0 < m := by positivity
  have h' y hy := momentumAt_energy_derivatives_on_band ϑ v hm₀ (hband y hy).1 (hband y hy).2
  have hM' (w ξ : ℝ) (hw : 0 < w) (hξ : ξ < 0) := (hM w ξ hw).2 hξ
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hfn : ContDiff ℝ ∞ (fun y => conj (f y)) := Complex.conjCLE.contDiff.comp hf
    have hfsn : ∀ y ∉ Ioo a b, conj (f y) = 0 := fun y hy => by rw [hfs y hy, map_zero]
    have hs : ∀ y, ‖deriv (fun x => conj (f x)) y‖ = ‖deriv f y‖ := by
      intro y
      have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
        ((hf.differentiable (by simp) y).hasDerivAt)).deriv
      change deriv (fun x => conj (f x)) y = conj (deriv f y) at hd
      rw [hd, Complex.norm_conj]
    have hp := radialPV_positive_l1_price ϑ n hC hM' v hab hfn hfsn hm (by positivity)
      h' hw (neg_pos.mpr hneg)
    let F := freeRadialSchwartz ϑ v t hf hfs
    let G := freeRadialSchwartz ϑ v (-t) hfn hfsn
    have he : ‖radialFourierOperator ϑ w (G.toLp 2 volume) - Complex.I • G.toLp 2 volume‖ ^ 2 =
        ‖radialFourierOperator ϑ w (F.toLp 2 volume) - (-Complex.I) • F.toLp 2 volume‖ ^ 2 := by
      rw [radialFreeL2_error_sq, radialFreeL2_error_sq]
      rw [← integral_neg_eq_self (μ := (volume : Measure ℝ))]
      apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      rw [radialMultiplier_neg]
      have hs : -radialMultiplier ϑ w ξ - Complex.I = -(radialMultiplier ϑ w ξ - -Complex.I) := by ring
      rw [hs, norm_neg]
      congr 2
      change ‖𝓕 (freeRadialColumn ϑ v (fun y => conj (f y)) (-t)) (-ξ)‖ =
          ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖
      rw [fourier_freeRadial_conj ϑ v f t ξ, Complex.norm_conj]
    change ‖radialFourierOperator ϑ w (F.toLp 2 volume) -
      (if 0 < t then Complex.I else -Complex.I) • F.toLp 2 volume‖ ^ 2 ≤ _
    rw [ite_eq_right hneg.not_gt, ← he, abs_of_neg hneg]
    simpa only [Complex.norm_conj, hs] using hp
  · simp only [ite_eq_left hpos, abs_of_pos hpos]
    exact radialPV_positive_l1_price ϑ n hC hM' v hab hf hfs hm (by positivity)
      h' hw hpos

/-- Both-end measurable radial compression on the canonical active-band width
has the same quantitative signed price on a compact smooth band column. -/
theorem activeBand_compressed_signed_moving_l1_price (d : Data) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (v : Space3) {a b : ℝ} (_hab : a < b)
      {S : Set ℝ} (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S) {f : ℝ → ℂ}
      (hf : ContDiff ℝ ∞ f) (hfs : ∀ y ∉ Ioo a b, f y = 0)
      {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁),
      (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ v y).1 ≤ E₁) → ∀ t ≠ (0 : ℝ),
      let u := (freeRadialSchwartz ϑ v 0 hf hfs).toLp 2 volume
      let P := radialBandProjection hS
      let m := m₀^2/E₁
      let sign := if 0 < t then Complex.I else -Complex.I
      ‖freeRadialPhase ϑ v (-t) (P (radialFourierOperator ϑ (width d j)
          (P (freeRadialPhase ϑ v t u)))) - sign • u‖ ^ 2 ≤
        (C/((width d j)*(|t| * m/(4*Real.pi)))^(n+1))^2 * (∫ y, ‖f y‖ ^ 2) +
        (radialMultiplierBound ϑ + 1)^2 *
          ((∫ y in a..b, ‖deriv f y‖ + ‖f y‖*(2*E₁)/(m/2))^2 / (|t| * m/2)) := by
  obtain ⟨C, hC, h⟩ := radialPV_signed_moving_band_l1_price ϑ n
  refine ⟨C, hC, ?_⟩
  intro j v a b hab S hS hInc f hf hfs m₀ E₁ hm₀ hE₁ hband t ht
  let u := (freeRadialSchwartz ϑ v 0 hf hfs).toLp 2 volume
  let g := (freeRadialSchwartz ϑ v t hf hfs).toLp 2 volume
  let P := radialBandProjection hS
  let z := if 0 < t then Complex.I else -Complex.I
  let T := radialFourierOperator ϑ (width d j)
  have heq : freeRadialPhase ϑ v t u = g := by
    apply Lp.ext
    filter_upwards [freeRadialPhase_ae ϑ v t u,
      (freeRadialSchwartz ϑ v 0 hf hfs).coeFn_toLp 2 volume,
      (freeRadialSchwartz ϑ v t hf hfs).coeFn_toLp 2 volume] with y ht' h₀ hₜ
    change (freeRadialPhase ϑ v t u) y = g y
    rw [ht', freeRadialColumn, show u y = _ from h₀, show g y = _ from hₜ]
    change cis (-(t * (momentumAt ϑ v y).1)) * freeRadialColumn ϑ v f 0 y =
      freeRadialColumn ϑ v f t y
    simp [freeRadialColumn, cis]
  have hPg : P g = g := by
    apply radialBandProjection_fixed hS
    filter_upwards [(freeRadialSchwartz ϑ v t hf hfs).coeFn_toLp 2 volume] with y hy hnot
    change g y = 0
    rw [show g y = _ from hy]
    change freeRadialColumn ϑ v f t y = 0
    rw [freeRadialColumn, hfs y (fun hmem => hnot (hInc hmem)), mul_zero]
  have hu : freeRadialPhase ϑ v (-t) g = u := by
    rw [← heq, freeRadialPhase_neg_apply]
  have he : freeRadialPhase ϑ v (-t) (P (T (P (freeRadialPhase ϑ v t u)))) - z • u =
      freeRadialPhase ϑ v (-t) (P (T g - z • g)) := by
    rw [heq, hPg, map_sub, map_smul, hPg, map_sub, map_smul, hu]
  change ‖freeRadialPhase ϑ v (-t) (P (T (P (freeRadialPhase ϑ v t u)))) - z • u‖ ^ 2 ≤ _
  rw [he, (freeRadialPhase ϑ v (-t)).norm_map]
  exact (pow_le_pow_left₀ (norm_nonneg _) (radialBandProjection_norm_le hS (T g - z • g)) 2).trans
    (h v hab hf hfs hm₀ hE₁ hband (width d j) (width_bounds d j).1 t ht)

/-- The squared signed error integrates over the true product measure.
The compact band, energy and mass thresholds, and amplitude bounds can all
be chosen anew at each physical scale. The spectral price uses no angular
derivatives. -/
theorem activeBand_product_signed_moving_l1_price (d : Data) (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      {v : X → Space3} (hv : Measurable v) (j : ℕ) {a b : ℝ} (_hab : a < b)
      {S : Set ℝ} (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S)
      (u : RadialProductL2 μ) {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁)
      (N : X → ℝ),
      let m := m₀^2 / E₁
      Integrable (fun x => N x ^ 2) μ →
      (∀ᵐ x ∂μ, radialSection u x = 0 ∨ 0 ≤ N x ∧ ∃ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
        (hfs : ∀ y ∉ Ioo a b, f y = 0),
        radialSection u x = (freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume ∧
        (∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ (v x) y).1 ≤ E₁) ∧
        (∫ y in a..b, ‖deriv f y‖ + ‖f y‖*(2*E₁)/(m/2)) ≤ N x) →
      ∀ t ≠ (0 : ℝ),
      let z := if 0 < t then Complex.I else -Complex.I
      ‖productRadialConjugate ϑ hv (compressedRadialBandOperator ϑ (width d j) hS) t u - z • u‖^2 ≤
        (C / (width d j * (|t| * m / (4 * Real.pi)))^(n+1))^2 * ‖u‖^2 +
        ((radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)) *
          ∫ x, N x ^ 2 ∂μ := by
  obtain ⟨C, hC, h⟩ := activeBand_compressed_signed_moving_l1_price d ϑ n
  refine ⟨C, hC, ?_⟩
  intro X inst μ v hv j a b hab S hS hInc u m₀ E₁ hm₀ hE₁ N
  dsimp only
  intro hInt hcol t ht
  let m := m₀^2 / E₁
  let z := if 0 < t then Complex.I else -Complex.I
  let T := compressedRadialBandOperator ϑ (width d j) hS
  let L := (C / (width d j * (|t| * m / (4 * Real.pi)))^(n+1))^2
  let D := (radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)
  let J := fun x => N x ^ 2
  let U := radialFubini μ u
  let V := radialFubini μ (productRadialConjugate ϑ hv T t u)
  let R := radialFubini μ (productRadialConjugate ϑ hv T t u - z • u)
  have hR : R = V - z • U := by simp only [R, V, U, map_sub, map_smul]
  have hpoint : ∀ᵐ x ∂μ, ‖R x‖^2 ≤ L * ‖U x‖^2 + D * J x := by
    rw [hR]
    filter_upwards [hcol, Lp.coeFn_sub V (z • U), Lp.coeFn_smul z U, ae_radialFubini u,
      ae_radialFubini (productRadialConjugate ϑ hv T t u),
      ae_productRadialConjugate_section ϑ hv T t u] with x hx hs hz hU hV hT
    rcases hx with hzero | ⟨_hN, f, hf, hfs, hu, hb, hn⟩
    · have hu : U x = 0 := hU.trans hzero
      have hzeroV : V x = 0 := by
        rw [show V x = _ from hV, hT, hzero, map_zero, map_zero, map_zero]
      rw [hs, Pi.sub_apply, hz, Pi.smul_apply, hu, hzeroV, smul_zero, sub_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
      dsimp only [D, J]
      positivity
    have hbnd := h j (v x) hab hS hInc hf hfs hm₀ hE₁ hb t ht
    rw [hs, Pi.sub_apply, hz, Pi.smul_apply]
    change ‖V x - z • U x‖ ^ 2 ≤ _
    rw [show V x = _ from hV, show U x = _ from hU, hT, hu]
    change ‖freeRadialPhase ϑ (v x) (-t) (T (freeRadialPhase ϑ (v x) t
        ((freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume))) -
          z • ((freeRadialSchwartz ϑ (v x) 0 hf hfs).toLp 2 volume)‖^2 ≤ _
    rw [freeRadialSchwartz_zero_sq]
    refine hbnd.trans ?_
    have hn' : 0 ≤ ∫ y in a..b, ‖deriv f y‖ + ‖f y‖*(2*E₁)/(m/2) :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => by positivity)
    have hh := pow_le_pow_left₀ hn' hn 2
    have hd : 0 ≤ |t| * m / 2 := by positivity
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh hd) (sq_nonneg _))).trans_eq ?_
    change L * (∫ y, ‖f y‖ ^ 2) +
      (radialMultiplierBound ϑ + 1)^2 * (J x / (|t| * m / 2)) = _
    dsimp only [D]
    ring
  have hRInt : Integrable (fun x => ‖R x‖^2) μ := (Lp.memLp R).integrable_norm_pow (by norm_num)
  have hUInt : Integrable (fun x => ‖U x‖^2) μ := (Lp.memLp U).integrable_norm_pow (by norm_num)
  have hJInt : Integrable J μ := hInt
  have hsum := integral_mono_ae hRInt ((hUInt.const_mul L).add (hJInt.const_mul D)) hpoint
  change (∫ x, ‖R x‖^2 ∂μ) ≤ ∫ x, L * ‖U x‖^2 + D * J x ∂μ at hsum
  rw [integral_add (hUInt.const_mul L) (hJInt.const_mul D), integral_const_mul, integral_const_mul,
    ← radialBochner_norm_sq, ← radialBochner_norm_sq] at hsum
  change ‖productRadialConjugate ϑ hv T t u - z • u‖ ^ 2 ≤ L * ‖u‖ ^ 2 + D * ∫ x, J x ∂μ
  simpa only [R, U, (radialFubini μ).norm_map] using hsum

end QG.Scalar.Scattering
