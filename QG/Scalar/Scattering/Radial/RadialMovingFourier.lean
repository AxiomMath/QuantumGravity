import QG.Scalar.Scattering.Radial.RadialFreeLimit

/-! Uniform nonstationary Fourier estimates on moving timelike radial bands. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private continuous_momentumAt_energy_twice phaseProduct
  from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem momentumAt_energy_second_bound (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ 2 * (momentumAt ϑ v y).1 := by
  let E := fun z => (momentumAt ϑ v z).1
  let m := massAt ϑ
  have hEq : deriv E = fun z => m z ^ 2 / E z := by
    funext z
    exact (hasDerivAt_momentumAt_energy ϑ v z).deriv
  have hE : 0 < E y := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  have hESq : E y ^ 2 = ‖v‖ ^ 2 + m y ^ 2 := Real.sq_sqrt (by positivity)
  have hdy : 0 ≤ m y ^ 2 / E y := by positivity
  have hdyE : m y ^ 2 / E y ≤ E y := by
    apply (div_le_iff₀ hE).mpr
    nlinarith [sq_nonneg ‖v‖]
  have hm : HasDerivAt m (m y) y := (Real.hasDerivAt_exp y).const_mul ϑ.massUnit
  have hd := ((hm.pow 2).div (hasDerivAt_momentumAt_energy ϑ v y) hE.ne').deriv
  change deriv (fun z => m z ^ 2 / E z) y =
    (2 * m y ^ (2-1 : ℕ) * m y * E y - m y ^ 2 * (m y ^ 2 / E y)) / E y ^ 2 at hd
  change |deriv (deriv E) y| ≤ _
  rw [hEq, hd]
  have he : (2 * m y ^ (2-1 : ℕ) * m y * E y - m y ^ 2 * (m y ^ 2 / E y)) / E y ^ 2 =
      2 * (m y ^ 2 / E y) - (m y ^ 2 / E y)^2 / E y := by
    norm_num only [Nat.sub_self, Nat.reduceSub, pow_one]
    field_simp [hE.ne']
  rw [he]
  have hsq : (m y ^ 2 / E y)^2 / E y ≤ m y ^ 2 / E y := by
    apply (div_le_iff₀ hE).mpr
    nlinarith [mul_nonneg hdy (sub_nonneg.mpr hdyE)]
  rw [abs_of_nonneg (by linarith)]
  linarith [div_nonneg (sq_nonneg (m y ^ 2 / E y)) hE.le]

/-- The phase derivative is bounded below by the squared mass floor divided
by the energy ceiling. Its second derivative costs at most twice the ceiling. -/
theorem momentumAt_energy_derivatives_on_band (ϑ : Cutoff) (v : Space3)
    {m₀ E₁ : ℝ} (hm₀ : 0 < m₀) {y : ℝ}
    (hm : m₀ ≤ massAt ϑ y) (hE : (momentumAt ϑ v y).1 ≤ E₁) :
    m₀^2 / E₁ ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ 2 * E₁ := by
  rw [(hasDerivAt_momentumAt_energy ϑ v y).deriv]
  have hEp := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) hEp hE |>.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm₀.le hm _) hEp.le),
    (momentumAt_energy_second_bound ϑ v y).trans (mul_le_mul_of_nonneg_left hE (by norm_num))⟩

private theorem fourier_freeRadialColumn_interval (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hfs : ∀ y ∉ Ioo a b, f y = 0) (t ξ : ℝ) :
    𝓕 (freeRadialColumn ϑ v f t) ξ =
      ∫ y in a..b, cis (-(t * (momentumAt ϑ v y).1) - (2 * Real.pi * ξ) * y) * f y := by
  have hphase : 𝓕 (freeRadialColumn ϑ v f t) ξ =
      ∫ y, cis (-(t * (momentumAt ϑ v y).1) - (2 * Real.pi * ξ) * y) * f y := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    rw [freeRadialColumn, smul_eq_mul, show -2 * Real.pi * y * ξ = -((2 * Real.pi * ξ) * y) by ring,
      ← show cis (-((2 * Real.pi * ξ) * y)) =
        Complex.exp ((↑(-((2 * Real.pi * ξ) * y)) : ℂ) * Complex.I) from by rw [cis, mul_comm Complex.I],
      ← mul_assoc, ← phaseProduct]
    congr 2
    ring
  let g := fun y => cis (-(t * (momentumAt ϑ v y).1) - (2 * Real.pi * ξ) * y) * f y
  have hind : (Ioc a b).indicator g = g := by
    ext y
    by_cases hy : y ∈ Ioc a b
    · exact indicator_of_mem hy g
    · rw [indicator_of_notMem hy]
      change 0 = _ * f y
      rw [hfs _ (fun h => hy ⟨h.1, h.2.le⟩), mul_zero]
  rw [hphase, intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
  exact congrArg (fun j : ℝ → ℂ => ∫ y, j y) hind.symm

/-- One integration by parts controls both the wrong half-axis and a strip
inside the correct half-axis whose width grows linearly in the date. -/
theorem freeRadialColumn_fourier_moving_bound (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m F₀ F₁ M : ℝ}
    (hm : 0 < m) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧ ‖f y‖ ≤ F₀ ∧ ‖deriv f y‖ ≤ F₁ ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {t ξ : ℝ} (ht : 0 < t) (hξ : -(t*m)/(4*Real.pi) ≤ ξ) :
    ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ≤ (b-a) * (F₁ + F₀*M/(m/2)) / (t*m + 2*Real.pi*ξ) := by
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
  have he := radial_nonstationary_bound hab (half_pos hm) hF₀ hF₁ hM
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
band with the supplied common phase and packet derivative bounds. -/
theorem freeRadialColumn_fourier_moving_tail (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ y ∉ Ioo a b, f y = 0) {m F₀ F₁ M : ℝ}
    (hm : 0 < m) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁) (hM : 0 ≤ M)
    (hband : ∀ y ∈ Icc a b,
      m ≤ deriv (fun z => (momentumAt ϑ v z).1) y ∧ ‖f y‖ ≤ F₀ ∧ ‖deriv f y‖ ≤ F₁ ∧
      |deriv (deriv (fun z => (momentumAt ϑ v z).1)) y| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    (∫ ξ in Ioi (-(t*m)/(4*Real.pi)), ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖^2) ≤
      ((b-a) * (F₁ + F₀*M/(m/2)))^2 / (t*m/2) := by
  let R := -(t*m)/(4*Real.pi)
  let q := t*m/2
  let N := (b-a)*(F₁ + F₀*M/(m/2))
  have hq : 0 < q := by positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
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
      have h := freeRadialColumn_fourier_moving_bound ϑ v hab (hf.of_le (by simp)) hfs
        hm hF₀ hF₁ hM hband ht (le_of_lt hξ)
      have hξq := hq.trans_le (hden ξ hξ).1
      have hh := h.trans (div_le_div_of_nonneg_left hN hξq (hden ξ hξ).2)
      change ‖𝓕 (freeRadialColumn ϑ v f t) ξ‖ ≤ N / (ξ-R+q) at hh
      rw [← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2)
  rw [integral_const_mul, hcompVal] at hl
  exact hl

end QG.Scalar.Scattering
