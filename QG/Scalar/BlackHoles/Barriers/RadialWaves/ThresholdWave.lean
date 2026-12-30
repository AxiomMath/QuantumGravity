import QG.Scalar.BlackHoles.Barriers.RadialWaves.ThresholdTransfer
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! Reconstruction of both radial Cauchy data in the basis that stays
regular at zero frequency. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

def thresholdWave (V : ℝ → ℝ) (k x : ℝ) : ℂ :=
  let q := thresholdPair V k x
  (thresholdCos k x : ℂ)*q.1 + (thresholdSin k x : ℂ)*q.2

def thresholdVelocity (V : ℝ → ℝ) (k x : ℝ) : ℂ :=
  let q := thresholdPair V k x
  (-(k:ℂ)^2) * (thresholdSin k x : ℂ)*q.1 + (thresholdCos k x : ℂ)*q.2

variable {V : ℝ → ℝ} (hV : Continuous V) (hM : Integrable (thresholdEnvelope V))
  {k : ℝ} (hk : |k| ≤ 1)

include hV hM hk in
private theorem thresholdPair_hasDerivAt (x : ℝ) :
    HasDerivAt (thresholdPair V k) (thresholdKernel V k 0 x (thresholdPair V k x)) x :=
  series_deriv (thresholdKernel_on hV hM k) (thresholdDatum_norm hk) (mem_univ 0) x

private theorem thresholdSin_hasDerivAt_complex (k x : ℝ) :
    HasDerivAt (fun y => (thresholdSin k y : ℂ)) (thresholdCos k x : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (thresholdSin_hasDerivAt k x)

private theorem thresholdCos_hasDerivAt_complex (k x : ℝ) :
    HasDerivAt (fun y => (thresholdCos k y : ℂ)) (-(k:ℂ)^2 * (thresholdSin k x : ℂ)) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (thresholdCos_hasDerivAt k x)
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
    using h

include hV hM hk

theorem thresholdWave_hasDerivAt (x : ℝ) :
    HasDerivAt (thresholdWave V k) (thresholdVelocity V k x) x := by
  have hq := thresholdPair_hasDerivAt hV hM hk x
  have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hq
  have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hq
  exact (((thresholdCos_hasDerivAt_complex k x).mul h₁).add
    ((thresholdSin_hasDerivAt_complex k x).mul h₂)).congr_deriv (by
      let C := (thresholdCos k x : ℂ)
      let S := (thresholdSin k x : ℂ)
      let q := thresholdPair V k x
      let F := C*q.1+S*q.2
      change (-(k:ℂ)^2*S)*q.1 + C*(-S*(V x : ℂ)*F) +
        (C*q.2 + S*(C*(V x : ℂ)*F)) = -(k:ℂ)^2*S*q.1+C*q.2
      ring)

theorem thresholdVelocity_hasDerivAt (x : ℝ) :
    HasDerivAt (thresholdVelocity V k) (((V x : ℂ)-(k:ℂ)^2)*thresholdWave V k x) x := by
  have hq := thresholdPair_hasDerivAt hV hM hk x
  have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hq
  have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hq
  have hw : (thresholdCos k x : ℂ)^2 + (k:ℂ)^2*(thresholdSin k x : ℂ)^2 = 1 := by
    exact_mod_cast threshold_free_wronskian k x
  exact (((thresholdSin_hasDerivAt_complex k x).const_mul (-(k:ℂ)^2)).mul h₁ |>.add
    ((thresholdCos_hasDerivAt_complex k x).mul h₂)).congr_deriv (by
      let C := (thresholdCos k x : ℂ)
      let S := (thresholdSin k x : ℂ)
      let q := thresholdPair V k x
      let F := C*q.1+S*q.2
      change (-(k:ℂ)^2*C)*q.1 + (-(k:ℂ)^2*S)*(-S*(V x : ℂ)*F) +
        ((-(k:ℂ)^2*S)*q.2 + C*(C*(V x : ℂ)*F)) = ((V x : ℂ)-(k:ℂ)^2)*F
      change C^2+(k:ℂ)^2*S^2 = 1 at hw
      unfold F
      linear_combination (V x : ℂ)*(C*q.1+S*q.2)*hw)

theorem thresholdWave_eq (x : ℝ) :
    -iteratedDeriv 2 (thresholdWave V k) x + (V x : ℂ)*thresholdWave V k x =
      (k : ℂ)^2 * thresholdWave V k x := by
  rw [show 2 = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,
    show deriv (thresholdWave V k) = thresholdVelocity V k from
      funext fun y => (thresholdWave_hasDerivAt hV hM hk y).deriv,
    (thresholdVelocity_hasDerivAt hV hM hk x).deriv]
  ring

theorem thresholdWave_contDiff : ContDiff ℝ 2 (thresholdWave V k) := by
  have hd : Differentiable ℝ (thresholdWave V k) :=
    fun x => (thresholdWave_hasDerivAt hV hM hk x).differentiableAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,contDiff_succ_iff_deriv,
    show deriv (thresholdWave V k) = thresholdVelocity V k from
      funext fun x => (thresholdWave_hasDerivAt hV hM hk x).deriv]
  refine ⟨hd,by simp,contDiff_one_iff_deriv.mpr ⟨
    fun x => (thresholdVelocity_hasDerivAt hV hM hk x).differentiableAt,?_⟩⟩
  rw [show deriv (thresholdVelocity V k) = fun x => ((V x : ℂ)-(k:ℂ)^2)*thresholdWave V k x from
    funext fun x => (thresholdVelocity_hasDerivAt hV hM hk x).deriv]
  exact ((Complex.continuous_ofReal.comp hV).sub continuous_const).mul hd.continuous

omit hk

/-- The regular radial Cauchy data are jointly continuous in the two
components at threshold, at each fixed tortoise position. -/
theorem thresholdWave_data_continuousAt_zero (x : ℝ) :
    ContinuousAt (fun k => (thresholdWave V k x, thresholdVelocity V k x)) 0 := by
  have hq := thresholdPair_continuousAt_zero hV hM x
  have hc : Continuous fun k => (thresholdCos k x : ℂ) := by unfold thresholdCos; fun_prop
  have hs : Continuous fun k => (thresholdSin k x : ℂ) := by unfold thresholdSin; fun_prop
  have hk : Continuous fun k : ℝ => -(k:ℂ)^2 := by fun_prop
  have h₁ : ContinuousAt (fun k => (thresholdPair V k x).1) 0 :=
    continuous_fst.continuousAt.comp hq
  have h₂ : ContinuousAt (fun k => (thresholdPair V k x).2) 0 :=
    continuous_snd.continuousAt.comp hq
  exact (hc.continuousAt.mul h₁ |>.add (hs.continuousAt.mul h₂)).prodMk
    (((hk.continuousAt.mul hs.continuousAt).mul h₁).add (hc.continuousAt.mul h₂))

omit hV hM

private theorem thresholdCos_isBounded (k : ℝ) (l : Filter ℝ) :
    IsBoundedUnder (· ≤ ·) l (norm ∘ fun x => (thresholdCos k x : ℂ)) :=
  isBoundedUnder_of ⟨1,fun x => by
    simpa only [Function.comp_apply,thresholdCos,Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one (k*x)⟩

private theorem thresholdSin_isBounded {k : ℝ} (hk : k ≠ 0) (l : Filter ℝ) :
    IsBoundedUnder (· ≤ ·) l (norm ∘ fun x => (thresholdSin k x : ℂ)) :=
  isBoundedUnder_of ⟨|k|⁻¹,fun x => by
    rw [Function.comp_apply,thresholdSin_eq hk,Complex.norm_real,Real.norm_eq_abs,abs_div,←one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)⟩

private theorem threshold_free_value (k x : ℝ) :
    (thresholdCos k x : ℂ) + (thresholdSin k x : ℂ)*(Complex.I*(k:ℂ)) = cis (k*x) := by
  by_cases hk : k = 0
  · simp [hk,thresholdCos,cis]
  rw [thresholdCos,thresholdSin_eq hk,cis,
    mul_comm Complex.I ((k*x:ℝ):ℂ),Complex.exp_ofReal_mul_I]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hk]

include hV hM hk

/-- Positive frequencies satisfy the same differentiated incoming
normalization as the canonical Jost wave. -/
theorem thresholdWave_asymptote (hpos : 0 < k) :
    asymptote (thresholdWave V k) k atBot 1 0 := by
  have hq : Tendsto (thresholdPair V k) atBot (𝓝 (thresholdDatum k)) :=
    series_in (thresholdKernel_on hV hM k) (thresholdDatum_norm hk) (mem_univ 0)
  have h₁ : Tendsto (fun x => (thresholdPair V k x).1-1) atBot (𝓝 0) := by
    simpa only [Function.comp_apply,thresholdDatum,sub_self] using
      ((continuous_fst.tendsto _).comp hq).sub_const (1:ℂ)
  have h₂ : Tendsto (fun x => (thresholdPair V k x).2-Complex.I*(k:ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_apply,thresholdDatum,sub_self] using
      ((continuous_snd.tendsto _).comp hq).sub_const (Complex.I*(k:ℂ))
  have hC₁ := h₁.zero_mul_isBoundedUnder_le (thresholdCos_isBounded k atBot)
  have hC₂ := h₂.zero_mul_isBoundedUnder_le (thresholdCos_isBounded k atBot)
  have hS₁ := h₁.zero_mul_isBoundedUnder_le (thresholdSin_isBounded hpos.ne' atBot)
  have hS₂ := h₂.zero_mul_isBoundedUnder_le (thresholdSin_isBounded hpos.ne' atBot)
  unfold asymptote
  constructor
  · have h := hC₁.add hS₂
    rw [zero_add] at h
    refine h.congr' (.of_forall fun x => ?_)
    dsimp only [thresholdWave]
    rw [← threshold_free_value]
    ring
  · have hv := (hS₁.const_mul (-(k:ℂ)^2)).add hC₂
    rw [mul_zero,zero_add] at hv
    refine hv.congr' (.of_forall fun x => ?_)
    have h := (((thresholdWave_hasDerivAt hV hM hk x).sub
      ((hasDerivAt_cis k x).const_mul 1)).sub ((hasDerivAt_cis (-k) x).const_mul 0)).deriv
    change deriv (fun u => thresholdWave V k u - 1 * cis (k*u) - 0 * cis (-k*u)) x = _ at h
    rw [h]
    simp only [thresholdVelocity,one_mul,zero_mul,sub_zero]
    rw [← threshold_free_value]
    ring_nf
    simp [Complex.I_sq]

end QG.Scalar.Barriers
