import QG.ScalarModel.BlackHoles.Retarded
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Regularity and convergence of the canonical shock and polar initial data. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Topology Interval

namespace QG.Scalar.Barriers

private theorem trialWave_legendre_smooth (l : ℕ) : ContDiff ℝ ∞ (legendre l) := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ => (t^2-1)^l) :=
    ((contDiff_id.pow 2).sub contDiff_const).pow l
  have hd (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n (fun t : ℝ => (t^2-1)^l)) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hp
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv' (n := ∞)
  exact (hd l).div_const _

theorem trialWave_jin_smooth (k : ℝ) : ContDiff ℝ ∞ (jin k) := by
  have hc : ContDiff ℝ ∞ (fun v : ℝ => cis (-k*v)) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))).cexp
  unfold jin
  exact contDiff_const.mul hc

private theorem trialWave_shock_unit (m : ℝ) (l : ℕ) (k x : ℝ) :
    shock m l k x =
      (2*m*x) • ∫ t in (0:ℝ)..1, (legendre l (1-2*t) : ℂ) * jin k (-2*m*x*t) := by
  by_cases h : m*x = 0
  · have he : 2*m*x = 0 := by nlinarith only [h]
    simp [shock, he]
  · let f := fun v : ℝ => (legendre l (1+v/(m*x)) : ℂ) * jin k v
    have he : (∫ v in -2*m*x..0, f v) =
        (2*m*x) • ∫ t in (0:ℝ)..1, f (-2*m*x*t) := by
      have hs := intervalIntegral.smul_integral_comp_mul_left f (-2*m*x) (a := (0:ℝ)) (b := 1)
      rw [mul_zero,mul_one,intervalIntegral.integral_symm (-2*m*x) 0] at hs
      simpa only [show (-2:ℝ)*m*x = -(2*m*x) by ring, neg_smul, neg_inj] using hs.symm
    change (∫ v in -2*m*x..0, f v) = _
    rw [he]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have ht : 1 + (-2*m*x*t)/(m*x) = 1-2*t := by
      rw [show -2*m*x*t = (-2*t)*(m*x) by ring, mul_div_cancel_right₀ _ h]
      ring
    simp only [f,ht]

/-- The actual shock data are smooth in radius. The fixed-interval formula
also removes the apparent singularity at radius zero. -/
theorem trialWave_shock_smooth (m : ℝ) (l : ℕ) (k : ℝ) : ContDiff ℝ ∞ (shock m l k) := by
  rw [show shock m l k = fun x => (2*m*x) • ∫ t in (0:ℝ)..1,
    (legendre l (1-2*t) : ℂ) * jin k (-2*m*x*t) from funext (trialWave_shock_unit m l k)]
  apply contDiff_infty.mpr
  intro n
  have harg : ContDiff ℝ n (fun p : ℝ × ℝ => -2*m*p.1*p.2) :=
    (contDiff_const.mul contDiff_fst).mul contDiff_snd
  have hP : ContDiff ℝ n (fun p : ℝ × ℝ => (legendre l (1-2*p.2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (((trialWave_legendre_smooth l).of_le (by simp)).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_snd)))
  have hC := ((trialWave_jin_smooth k).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp harg
  have hI := QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral
    (O := (univ : Set ℝ)) (U := univ) isOpen_univ isOpen_univ (subset_univ _)
    (hP.mul hC).contDiffOn
  exact (contDiff_const.mul contDiff_id).smul (contDiffOn_univ.mp hI)

private theorem trialWave_shock_bounded {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (l : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ x > 0, ‖shock m l k x‖ ≤ C := by
  let A := fun t => (legendre l (1-2*t) : ℂ)
  let J := Real.sqrt (k/(4*Real.pi))
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hA : ContDiff ℝ ∞ A :=
    Complex.ofRealCLM.contDiff.comp ((trialWave_legendre_smooth l).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hAd : Continuous (deriv A) := (hA.deriv' (n := ∞)).continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hA.continuous.norm.continuousOn
  obtain ⟨N,hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hAd.norm.continuousOn
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A t‖ ≤ M := hM ⟨t,ht,rfl⟩
  have hbd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv A t‖ ≤ N := hN ⟨t,ht,rfl⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hb 0 (by simp))
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hbd 0 (by simp))
  refine ⟨(2*M+N)*J/k,by positivity,fun x hx => ?_⟩
  let s := 2*k*m*x
  have hs : 0 < s := by dsimp [s]; positivity
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let B := fun t => ((J : ℂ)/(Complex.I*s))*cis (s*t)
  have hD (t : ℝ) : HasDerivAt B (jin k (-2*m*x*t)) t := by
    refine ((hasDerivAt_cis s t).const_mul _).congr_deriv ?_
    have he : -k*(-2*m*x*t) = s*t := by dsimp [s]; ring
    unfold jin
    rw [he]
    change (J : ℂ) / (Complex.I*s) * (Complex.I*s*cis (s*t)) = (J:ℂ)*cis (s*t)
    field_simp [Complex.I_ne_zero, hsC]
  have hB : Continuous B := continuous_iff_continuousAt.mpr (fun t => (hD t).continuousAt)
  have hBj : Continuous (fun t => jin k (-2*m*x*t)) :=
    (trialWave_jin_smooth k).continuous.comp (continuous_const.mul continuous_id)
  have hnB (t : ℝ) : ‖B t‖ = J/s := by
    simp [B, norm_cis, Real.norm_eq_abs, abs_of_nonneg hJ, abs_of_pos hs]
  have hparts : (∫ t in (0:ℝ)..1, A t * jin k (-2*m*x*t)) =
      A 1 * B 1 - A 0 * B 0 - ∫ t in (0:ℝ)..1, deriv A t * B t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hA.continuous.continuousOn
      hB.continuousOn (fun t _ => (hA.differentiable (by simp) t).hasDerivAt) (fun t _ => hD t)
      (hAd.intervalIntegrable 0 1) (hBj.intervalIntegrable 0 1)
  have hprod (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A t * B t‖ ≤ M*(J/s) := by
    rw [norm_mul, hnB]
    exact mul_le_mul_of_nonneg_right (hb t ht) (by positivity)
  have hInt : ‖∫ t in (0:ℝ)..1, deriv A t * B t‖ ≤ N*(J/s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (C := N*(J/s)) (f := fun t => deriv A t*B t) (by
        intro t ht
        rw [norm_mul,hnB]
        have ht' : t ∈ Icc (0:ℝ) 1 := by
          simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
        exact mul_le_mul_of_nonneg_right (hbd t ht') (by positivity))
    simpa using h
  have hnorm : ‖∫ t in (0:ℝ)..1, A t * jin k (-2*m*x*t)‖ ≤ (2*M+N)*(J/s) := by
    rw [hparts]
    have he := (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hprod 1 (by simp)) (hprod 0 (by simp)))) hInt)
    exact he.trans (le_of_eq (by ring))
  rw [trialWave_shock_unit, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq ?_
  dsimp [s]
  field_simp

/-- The tail in the polar initial profile converges absolutely at every positive radius. -/
theorem trialWave_shock_tail_integrable {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (l : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => shock m l k y / (y : ℂ)^2) (Ioi x) := by
  obtain ⟨C,hC,hbound⟩ := trialWave_shock_bounded hm hk l
  have hmajor := (integrableOn_Ioi_rpow_of_lt
    (a := (-2 : ℝ)) (by norm_num) hx).const_mul C
  refine hmajor.mono' ?_ ?_
  · exact (((trialWave_shock_smooth m l k).continuous.measurable.div
      (Complex.continuous_ofReal.measurable.pow_const 2)).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hx.trans hy
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy'.le,
      show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hy'.le, Real.rpow_ofNat]
    exact div_le_div_of_nonneg_right (hbound y hy') (by positivity)

private theorem trialWave_shock_tail_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (l : ℕ) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in Ioi x, shock m l k y / (y : ℂ)^2) (Ioi 0) := by
  let f (y : ℝ) := shock m l k y / (y : ℂ)^2
  have hpow : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ)^2) := Complex.ofRealCLM.contDiff.pow 2
  have hf : ContDiffOn ℝ ∞ f (Ioi 0) := by
    unfold f
    simp only [div_eq_mul_inv]
    exact (trialWave_shock_smooth m l k).contDiffOn.mul
      (hpow.contDiffOn.fun_inv (fun y hy =>
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < y from hy).ne')))
  have hInt (x : ℝ) (hx : 0 < x) : IntegrableOn f (Ioi x) :=
    trialWave_shock_tail_integrable hm hk l hx
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun z => ∫ y in Ioi z, f y) (-f x) x := by
    obtain ⟨a,ha,hax⟩ := exists_between (show 0 < x from hx)
    have hc := hf.continuousOn.mono (Ioi_subset_Ioi ha.le)
    have hi : IntervalIntegrable f volume a x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).2
        ((hInt a ha).mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_hasDerivAt_right hi
      (hc.stronglyMeasurableAtFilter isOpen_Ioi x hax)
      (hc.continuousAt (Ioi_mem_nhds hax))
    refine (h.const_sub (∫ y in Ioi a, f y)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hax] with t ht
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (hInt a ha) (le_of_lt ht)]
    abel
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    hf.neg.congr (fun x hx => (hd x hx).deriv)⟩

/-- The constant density term in the canonical polar profile is a
convergent integral over the fixed support interval. -/
theorem trialWave_polar_density_integral {f : ℝ → ℝ} {a b : ℝ} (hf : smoothDensity f a b)
    (m : ℝ) (l : ℕ) (k : ℝ) :
    Integrable (fun y => (f y : ℂ) * shock m l k y) ∧
    (∫ y, (f y : ℂ) * shock m l k y) = ∫ y in a..b, (f y : ℂ) * shock m l k y := by
  let F (y : ℝ) := (f y : ℂ) * shock m l k y
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (hf.1 0).continuous).mul
      (trialWave_shock_smooth m l k).continuous
  have hsub : Function.support F ⊆ Function.support f := fun y hy => by
    by_contra hz
    have he : f y = 0 := not_ne_iff.mp hz
    exact hy (by simp [F,he])
  have hs : Function.support F ⊆ Ioo a b :=
    hsub.trans (subset_closure.trans hf.2.2.2)
  have hc : HasCompactSupport F :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc)
  exact ⟨hF.integrable_of_hasCompactSupport hc,
    (intervalIntegral.integral_eq_integral_of_support_subset (hs.trans Ioo_subset_Ioc_self)).symm⟩

/-- The canonical polar profile is smooth on the positive radius axis. -/
theorem trialWave_polarJoin_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {l : ℕ} (hl : validMode .polar l) (f : ℝ → ℝ) :
    ContDiffOn ℝ ∞ (polarJoin m l f k) (Ioi 0) := by
  let σ : ℝ := 6 / ((l : ℝ) * (l + 1) - 2)
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl (by decide)
  have hσ : 0 < σ := by
    apply div_pos (by norm_num)
    nlinarith only [hl', mul_nonneg (show 0 ≤ (l : ℝ) by positivity) (sub_nonneg.mpr hl')]
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ => 2 * σ / (x + σ)) (Ioi 0) :=
    contDiffOn_const.div (contDiffOn_id.add contDiffOn_const)
      (fun x hx => (add_pos (show 0 < x from hx) hσ).ne')
  have hcast := Complex.ofRealCLM.contDiff.comp_contDiffOn hg
  have hmul := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_id (𝕜 := ℝ)
    (n := ∞) (s := Ioi (0 : ℝ)))
  exact ((trialWave_shock_smooth m l k).contDiffOn.sub
    ((hmul.mul hcast).mul (trialWave_shock_tail_smooth hm hk l))).add
    (hcast.mul contDiffOn_const)

end QG.Scalar.Barriers
