import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOptics
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivative bounds for the optical delay kernel at positive radius. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.BH
open scoped NNReal Topology

namespace QG.Scalar.Barriers

private def aheadCore (x : ℝ) : ℝ :=
  if 1 ≤ x then 2 * Real.log x + x⁻¹ else x

private def aheadCoreDeriv (x : ℝ) : ℝ :=
  if 1 ≤ x then 2 / x - 1 / x^2 else 1

private theorem aheadCore_of_le {x : ℝ} (hx : x ≤ 1) : aheadCore x = x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [aheadCore]
  · rw [aheadCore, ite_eq_right (not_le.mpr h)]

private theorem aheadCore_log_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 2 * Real.log t + t⁻¹) (2 / x - 1 / x^2) x := by
  have h := ((Real.hasDerivAt_log hx.ne').const_mul 2).add (hasDerivAt_inv hx.ne')
  change HasDerivAt (fun t : ℝ => 2 * Real.log t + t⁻¹) _ x at h
  simpa only [div_eq_mul_inv, one_mul, sub_eq_add_neg] using h

private theorem aheadCore_hasDerivAt (x : ℝ) :
    HasDerivAt aheadCore (aheadCoreDeriv x) x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [aheadCoreDeriv, ite_eq_right (not_le.mpr h)]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    exact aheadCore_of_le (mem_Iio.mp ht).le
  · have he : aheadCoreDeriv 1 = 1 := by norm_num [aheadCoreDeriv]
    rw [he]
    have h₁ : HasDerivWithinAt aheadCore 1 (Iic 1) 1 :=
      (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun t ht => aheadCore_of_le ht) self_mem_Iic
    have h₂ : HasDerivWithinAt aheadCore 1 (Ici 1) 1 := by
      have hlog := (aheadCore_log_deriv (show (0 : ℝ) < 1 by norm_num)).hasDerivWithinAt
        (s := Ici (1 : ℝ))
      norm_num at hlog
      exact hlog.congr_of_mem (fun t ht => ite_eq_left ht) self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h₁.union h₂
  · rw [aheadCoreDeriv, ite_eq_left h.le]
    refine (aheadCore_log_deriv (zero_lt_one.trans h)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact ite_eq_left (mem_Ioi.mp ht).le

private theorem aheadCoreDeriv_bounds (x : ℝ) : aheadCoreDeriv x ∈ Icc 0 2 := by
  by_cases hx : 1 ≤ x
  · have hx₀ := zero_lt_one.trans_le hx
    rw [aheadCoreDeriv, ite_eq_left hx]
    constructor
    · apply sub_nonneg.mpr
      calc
        _ ≤ 1 / x := one_div_le_one_div_of_le hx₀ (by nlinarith)
        _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hx₀.le
    · exact (sub_le_self _ (by positivity)).trans
        ((div_le_iff₀ hx₀).mpr (by linarith))
  · rw [aheadCoreDeriv, ite_eq_right hx]
    exact ⟨zero_le_one, one_le_two⟩

private theorem aheadCoreDeriv_weighted {x : ℝ} (hx : 0 ≤ x) :
    x * aheadCoreDeriv x ∈ Icc 0 2 := by
  refine ⟨mul_nonneg hx (aheadCoreDeriv_bounds x).1, ?_⟩
  by_cases h : 1 ≤ x
  · have hx₀ := zero_lt_one.trans_le h
    rw [aheadCoreDeriv, ite_eq_left h, show x * (2/x - 1/x^2) = 2 - 1/x by
      field_simp]
    exact sub_le_self _ (by positivity)
  · rw [aheadCoreDeriv, ite_eq_right h, mul_one]
    exact (lt_of_not_ge h).le.trans one_le_two

private theorem ahead_eq_core {p : ℝ} (hp : 0 < p) (a : ℝ) :
    ahead p a = aheadCore (max 0 (1+a/p)) := by
  by_cases ha : 0 ≤ a
  · have hx : 1 ≤ 1 + a/p := le_add_of_nonneg_right (div_nonneg ha hp.le)
    have hpa : 0 < p + a := add_pos_of_pos_of_nonneg hp ha
    have he : (1 + a/p)⁻¹ = p/(p+a) := by field_simp
    rw [ahead, ite_eq_left ha, max_eq_right (zero_le_one.trans hx), aheadCore, ite_eq_left hx, he]
  · have hx : max 0 (1+a/p) ≤ 1 := max_le zero_le_one
      (by linarith [div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hp.le])
    rw [ahead, ite_eq_right ha, aheadCore_of_le hx]

private def aheadMovingDeriv (U v q : ℝ) : ℝ :=
  let x := (U-q)/(U-v)
  if 0 < U-q then (x * aheadCoreDeriv x) / (U-v) else 0

private theorem aheadMoving_hasDerivAt {U v q : ℝ} (hp : 0 < U-v) :
    HasDerivAt (fun w => ahead (U-w) (w-q)) (aheadMovingDeriv U v q) v := by
  let x := (U-q)/(U-v)
  have he : (fun w => ahead (U-w) (w-q)) =ᶠ[𝓝 v]
      (fun w => aheadCore (max 0 ((U-q)/(U-w)))) := by
    filter_upwards [Iio_mem_nhds (sub_pos.mp hp)] with w hw
    have hw' := sub_pos.mpr (mem_Iio.mp hw)
    rw [ahead_eq_core hw' _, show 1 + (w-q)/(U-w) = (U-q)/(U-w) by
      field_simp; ring]
  by_cases hq : 0 < U-q
  · have hi := (hasDerivAt_const v (U-q)).div ((hasDerivAt_id v).const_sub U) hp.ne'
    have hi' : HasDerivAt (fun w => (U-q)/(U-w)) (x/(U-v)) v := by
      change HasDerivAt (fun w => (U-q)/(U-w)) _ v at hi
      simpa only [id_eq, zero_mul, zero_sub, mul_neg, mul_one, neg_neg, x, div_div, ← pow_two] using hi
    have hd := (aheadCore_hasDerivAt x).comp v hi'
    rw [aheadMovingDeriv, ite_eq_left hq]
    convert hd.congr_of_eventuallyEq (he.trans ?_) using 1
    · ring
    · filter_upwards [Iio_mem_nhds (sub_pos.mp hp)] with w hw
      rw [max_eq_right (div_nonneg hq.le (sub_pos.mpr (mem_Iio.mp hw)).le), Function.comp_apply]
  · rw [aheadMovingDeriv, ite_eq_right hq]
    refine (hasDerivAt_const v (aheadCore 0)).congr_of_eventuallyEq (he.trans ?_)
    filter_upwards [Iio_mem_nhds (sub_pos.mp hp)] with w hw
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hq) (sub_pos.mpr (mem_Iio.mp hw)).le)]

private theorem aheadMovingDeriv_bounds {U v q : ℝ} (hp : 0 < U-v) :
    aheadMovingDeriv U v q ∈ Icc 0 (2/(U-v)) := by
  by_cases hq : 0 < U-q
  · rw [aheadMovingDeriv, ite_eq_left hq]
    obtain ⟨hlo, hhi⟩ := aheadCoreDeriv_weighted (div_nonneg hq.le hp.le)
    exact ⟨div_nonneg hlo hp.le, div_le_div_of_nonneg_right hhi hp.le⟩
  · rw [aheadMovingDeriv, ite_eq_right hq]
    exact ⟨le_rfl, by positivity⟩

private def aheadFixedDeriv (p v q : ℝ) : ℝ :=
  let x := 1 + (v-q)/p
  if 0 < x then aheadCoreDeriv x / p else 0

private theorem aheadFixed_hasDerivAt {p v q : ℝ} (hp : 0 < p) (hq : q ≠ v+p) :
    HasDerivAt (fun w => ahead p (w-q)) (aheadFixedDeriv p v q) v := by
  let A := fun w : ℝ => 1 + (w-q)/p
  have hi : HasDerivAt A (1/p) v := by
    have h := (((hasDerivAt_id v).sub_const q).div_const p).const_add 1
    exact h
  have he : (fun w => ahead p (w-q)) = fun w => aheadCore (max 0 (A w)) := by
    funext w
    exact ahead_eq_core hp _
  have hne : A v ≠ 0 := by
    intro hz
    change 1+(v-q)/p = 0 at hz
    apply hq
    have hh := (div_eq_iff hp.ne').mp (show (v-q)/p = -1 by linarith)
    linarith
  change HasDerivAt _ (if 0 < A v then aheadCoreDeriv (A v) / p else 0) v
  rw [he]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right (not_lt.mpr h.le)]
    refine (hasDerivAt_const v (aheadCore 0)).congr_of_eventuallyEq ?_
    filter_upwards [hi.continuousAt.eventually_lt continuousAt_const h] with w hw
    rw [max_eq_left hw.le]
  · rw [ite_eq_left h, div_eq_mul_inv]
    have hd := (aheadCore_hasDerivAt (A v)).comp v hi
    rw [one_div] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hi.continuousAt h] with w hw
    rw [max_eq_right hw.le, Function.comp_apply]

private theorem aheadFixedDeriv_bounds {p v q : ℝ} (hp : 0 < p) :
    aheadFixedDeriv p v q ∈ Icc 0 (2/p) := by
  by_cases hx : 0 < 1 + (v-q)/p
  · rw [aheadFixedDeriv, ite_eq_left hx]
    obtain ⟨hlo, hhi⟩ := aheadCoreDeriv_bounds (1 + (v-q)/p)
    exact ⟨div_nonneg hlo hp.le, div_le_div_of_nonneg_right hhi hp.le⟩
  · rw [aheadFixedDeriv, ite_eq_right hx]
    exact ⟨le_rfl, by positivity⟩

private theorem aheadCore_lipschitz : LipschitzWith 2 aheadCore := by
  rw [← lipschitzOnWith_univ]
  refine convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (aheadCore_hasDerivAt x).hasDerivWithinAt) (fun x _ => ?_)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (aheadCoreDeriv_bounds x).1]
  exact (aheadCoreDeriv_bounds x).2

theorem aheadFixed_lipschitz {p : ℝ} (hp : 0 < p) (q : ℝ) :
    LipschitzWith (Real.nnabs (2/p)) (fun v => ahead p (v-q)) := by
  have hA : LipschitzWith (Real.nnabs p⁻¹) (fun w : ℝ => 1 + (w-q)/p) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_pos (inv_pos.mpr hp),
      show 1 + (x-q)/p - (1 + (y-q)/p) = (x-y)/p by ring, abs_div, abs_of_pos hp]
    rw [div_eq_mul_inv, mul_comm]
  have h := aheadCore_lipschitz.comp (hA.const_max 0)
  have he : (2 : ℝ≥0) * Real.nnabs p⁻¹ = Real.nnabs (2/p) := by
    rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_nnabs, Real.coe_nnabs,
      abs_of_pos (inv_pos.mpr hp), abs_of_pos (by positivity : 0 < 2/p)]
    norm_num [div_eq_mul_inv]
  rw [he] at h
  have hf : (fun v => ahead p (v-q)) = aheadCore ∘ (fun w => max 0 (1+(w-q)/p)) := by
    funext w
    exact ahead_eq_core hp _
  rwa [hf]

private theorem ahead_sub_bound_ordered {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (a : ℝ) :
    |ahead p a - ahead z a| ≤ 2 * |Real.log (p/z)| + 1 := by
  have hz := hp.trans_le hpz
  by_cases ha : 0 ≤ a
  · have hp' : 0 < 1+a/p := by positivity
    have hz' : 0 < 1+a/z := by positivity
    have h₀ : Real.log (1+a/z) ≤ Real.log (1+a/p) :=
      Real.log_le_log hz' (by linarith [div_le_div_of_nonneg_left ha hp hpz])
    have h₁ : Real.log (1+a/p) - Real.log (1+a/z) ≤ Real.log (z/p) := by
      rw [← Real.log_div hp'.ne' hz'.ne']
      apply Real.log_le_log (div_pos hp' hz')
      apply (div_le_div_iff₀ hz' hp).mpr
      calc
        (1+a/p)*p = p+a := by field_simp
        _ ≤ z+a := by linarith
        _ = z*(1+a/z) := by field_simp
    have hlog : Real.log (z/p) = |Real.log (p/z)| := by
      rw [Real.log_div hz.ne' hp.ne', Real.log_div hp.ne' hz.ne',
        abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hp hpz))]
      ring
    have hpn : 0 ≤ p/(p+a) := by positivity
    have hzn : 0 ≤ z/(z+a) := by positivity
    have hpu : p/(p+a) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right ha)
    have hzu : z/(z+a) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right ha)
    rw [ahead, ahead, ite_eq_left ha, ite_eq_left ha, abs_le]
    constructor <;> linarith [abs_nonneg (Real.log (p/z))]
  · have ha' := le_of_not_ge ha
    have hpu : max 0 (1+a/p) ≤ 1 := max_le zero_le_one
      (by linarith [div_nonpos_of_nonpos_of_nonneg ha' hp.le])
    have hzu : max 0 (1+a/z) ≤ 1 := max_le zero_le_one
      (by linarith [div_nonpos_of_nonpos_of_nonneg ha' hz.le])
    rw [ahead, ahead, ite_eq_right ha, ite_eq_right ha, abs_le]
    constructor <;> linarith [le_max_left (0:ℝ) (1+a/p), le_max_left (0:ℝ) (1+a/z),
      abs_nonneg (Real.log (p/z))]

theorem aperture_ahead_sub_bound {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (a : ℝ) :
    |ahead p a - ahead z a| ≤ 2 * |Real.log (p/z)| + 1 := by
  rcases le_total p z with h | h
  · exact ahead_sub_bound_ordered hp h a
  · have he : |Real.log (z/p)| = |Real.log (p/z)| := by
      rw [Real.log_div hz.ne' hp.ne', Real.log_div hp.ne' hz.ne', abs_sub_comm]
    rw [abs_sub_comm, ← he]
    exact ahead_sub_bound_ordered hz h a

private theorem ahead_continuous_arg {p : ℝ} (hp : 0 < p) : Continuous (ahead p) := by
  have h : ahead p = fun a => aheadCore (max 0 (1+a/p)) := funext (ahead_eq_core hp)
  rw [h]
  exact aheadCore_lipschitz.continuous.comp (continuous_const.max (by fun_prop))

private theorem aheadCoreDeriv_measurable : Measurable aheadCoreDeriv := by
  unfold aheadCoreDeriv
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const

private theorem aheadMovingDeriv_measurable (U v : ℝ) :
    Measurable (aheadMovingDeriv U v) := by
  unfold aheadMovingDeriv
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (((by fun_prop : Measurable (fun q : ℝ => (U-q)/(U-v))).mul
      (aheadCoreDeriv_measurable.comp (by fun_prop))).div_const _) measurable_const

private theorem aheadFixedDeriv_measurable (z v : ℝ) :
    Measurable (aheadFixedDeriv z v) := by
  unfold aheadFixedDeriv
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    ((aheadCoreDeriv_measurable.comp (by fun_prop)).div_const _) measurable_const

private theorem ahead_integrand_aestronglyMeasurable {p z : ℝ} (hp : 0 < p) (hz : 0 < z)
    (v : ℝ) {ρ : ℝ → ℝ} (hρ : Integrable ρ) :
    AEStronglyMeasurable (fun q => (ahead p (v-q) - ahead z (v-q))*ρ q) := by
  have h₁ := (ahead_continuous_arg hp).comp (continuous_const.sub continuous_id : Continuous (v - ·))
  have h₂ := (ahead_continuous_arg hz).comp (continuous_const.sub continuous_id : Continuous (v - ·))
  exact (h₁.sub h₂).aestronglyMeasurable.mul hρ.aestronglyMeasurable

theorem aperture_ahead_integral_bound {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (v : ℝ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ₀ : ∀ q, 0 ≤ ρ q) :
    |∫ q, (ahead p (v-q) - ahead z (v-q))*ρ q| ≤
      (2 * |Real.log (p/z)| + 1) * ∫ q, ρ q := by
  let C := 2 * |Real.log (p/z)| + 1
  have hb (q : ℝ) : ‖(ahead p (v-q) - ahead z (v-q))*ρ q‖ ≤ C * ρ q := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ₀ q)]
    exact mul_le_mul_of_nonneg_right (aperture_ahead_sub_bound hp hz _) (hρ₀ q)
  have hC : Integrable (fun q => C * ρ q) := hρ.const_mul C
  have hf := hC.mono' (ahead_integrand_aestronglyMeasurable hp hz v hρ) (Eventually.of_forall hb)
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hf.norm hC hb)

theorem aperture_ahead_integral_derivative_bounds {U v z : ℝ} (hp : 0 < U-v) (hz : 0 < z)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ₀ : ∀ q, 0 ≤ ρ q) :
    ∃ d, HasDerivAt (fun w => ∫ q, (ahead (U-w) (w-q) - ahead z (w-q))*ρ q) d v ∧
      (-(2/z)) * (∫ q, ρ q) ≤ d ∧
      d ≤ (2/(U-v)) * ∫ q, ρ q := by
  let p := U-v
  let S := Iio (U - p/2)
  let C := 4/p + 2/z
  have hC : 0 ≤ C := by positivity
  have hS : S ∈ 𝓝 v := Iio_mem_nhds (by dsimp [p]; linarith)
  have hSpos {w : ℝ} (hw : w ∈ S) : 0 < U-w := by
    have h' := mem_Iio.mp hw
    change w < U - p/2 at h'
    linarith
  let f := fun w q => (ahead (U-w) (w-q) - ahead z (w-q))*ρ q
  let f' := fun q => (aheadMovingDeriv U v q - aheadFixedDeriv z v q)*ρ q
  have hfm : ∀ᶠ w in 𝓝 v, AEStronglyMeasurable (f w) :=
    Eventually.mono (show ∀ᶠ w in 𝓝 v, w ∈ S from hS)
      (fun w hw => ahead_integrand_aestronglyMeasurable (hSpos hw) hz w hρ)
  have hfb (q : ℝ) : ‖f v q‖ ≤ (2 * |Real.log (p/z)| + 1) * ρ q := by
    rw [show f v q = (ahead p (v-q) - ahead z (v-q))*ρ q from rfl,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ₀ q)]
    exact mul_le_mul_of_nonneg_right (aperture_ahead_sub_bound hp hz _) (hρ₀ q)
  have hfi : Integrable (f v) :=
    (hρ.const_mul _).mono' (ahead_integrand_aestronglyMeasurable hp hz v hρ)
      (Eventually.of_forall hfb)
  have hf'm : AEStronglyMeasurable f' :=
    ((aheadMovingDeriv_measurable U v).sub (aheadFixedDeriv_measurable z v)).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable
  have hdiff : ∀ᵐ q : ℝ ∂volume, HasDerivAt (f · q) (f' q) v := by
    filter_upwards [volume.ae_ne (v+z)] with q hq
    exact ((aheadMoving_hasDerivAt hp).sub (aheadFixed_hasDerivAt hz hq)).mul_const (ρ q)
  have hlip (q : ℝ) : LipschitzOnWith (Real.nnabs (C*ρ q)) (f · q) S := by
    have hmov : LipschitzOnWith (Real.nnabs (4/p)) (fun w => ahead (U-w) (w-q)) S := by
      apply (convex_Iio _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun w hw => (aheadMoving_hasDerivAt (hSpos hw)).hasDerivWithinAt)
      intro w hw
      have hwp : p/2 ≤ U-w := by
        have h' := mem_Iio.mp hw
        change w < U - p/2 at h'
        linarith
      obtain ⟨hlo, hhi⟩ := aheadMovingDeriv_bounds (q := q) (hSpos hw)
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hlo, Real.coe_nnabs,
        abs_of_pos (by positivity : 0 < 4/p)]
      refine hhi.trans ?_
      calc
        _ ≤ 2/(p/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hwp
        _ = _ := by ring
    refine lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy => ?_)
    have h₁ := hmov.dist_le_mul x hx y hy
    have h₂ := (aheadFixed_lipschitz hz q).dist_le_mul x y
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_pos (by positivity : 0 < 4/p)] at h₁
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_pos (by positivity : 0 < 2/z)] at h₂
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hC (hρ₀ q))]
    let D := ahead (U-x) (x-q) - ahead (U-y) (y-q)
    let G := ahead z (x-q) - ahead z (y-q)
    change |f x q - f y q| ≤ C * ρ q * dist x y
    rw [show f x q - f y q = (D-G)*ρ q by dsimp [f, D, G]; ring, abs_mul, abs_of_nonneg (hρ₀ q)]
    have htri : |D-G| ≤ C * dist x y := calc
      _ ≤ |D| + |G| := abs_sub _ _
      _ ≤ (4/p) * dist x y + (2/z) * dist x y := add_le_add h₁ h₂
      _ = _ := by simp only [C, add_mul]
    exact (mul_le_mul_of_nonneg_right htri (hρ₀ q)).trans_eq (by ring)
  obtain ⟨hf'i, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hS hfm hfi hf'm
    (Eventually.of_forall hlip) (hρ.const_mul C) hdiff
  refine ⟨_, hderiv, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hρ.const_mul _) hf'i (fun q => mul_le_mul_of_nonneg_right
      (by linarith only [(aheadFixedDeriv_bounds (v := v) (q := q) hz).2,
        (aheadMovingDeriv_bounds (q := q) hp).1]) (hρ₀ q))
  · rw [← integral_const_mul]
    exact integral_mono hf'i (hρ.const_mul _) (fun q => mul_le_mul_of_nonneg_right
      ((sub_le_self _ (aheadFixedDeriv_bounds (v := v) (q := q) hz).1).trans
        (aheadMovingDeriv_bounds hp).2) (hρ₀ q))

theorem aperture_ahead_integral_derivative {U v z : ℝ} (hp : 0 < U-v) (hz : 0 < z)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ₀ : ∀ q, 0 ≤ ρ q) :
    ∃ d, HasDerivAt (fun w => ∫ q, (ahead (U-w) (w-q) - ahead z (w-q))*ρ q) d v ∧
      d ≤ (2/(U-v)) * ∫ q, ρ q := by
  obtain ⟨d, hd, _, hu⟩ := aperture_ahead_integral_derivative_bounds hp hz hρ hρ₀
  exact ⟨d, hd, hu⟩

end QG.Scalar.Barriers
