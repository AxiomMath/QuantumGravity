import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTipPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The radial optical derivative and the vertex cancellation of its constant. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

private theorem normalizedScreen_weightedDerivative
    {q q₁ j j₁ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : HasDerivAt q (q₁ r) r) (hj : HasDerivAt j (j₁ r) r) :
    r^2 * deriv (fun t => q t + 2 * j t / t) r =
      r^2 * q₁ r + 2 * (r * j₁ r - j r) := by
  have hd := hq.add (((hj.const_mul 2).div (hasDerivAt_id' r) hr.ne'))
  rw [show deriv (fun t => q t + 2 * j t / t) r = _ from hd.deriv]
  field_simp [hr.ne']

/-- The second optical derivative of the radius-normalized screen is
the indicated combination of the metric and angular displacement jets. -/
theorem normalizedScreen_opticalDerivative
    {q q₁ q₂ j j₁ j₂ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : ∀ t > 0, HasDerivAt q (q₁ t) t) (hj : ∀ t > 0, HasDerivAt j (j₁ t) t)
    (hq₁ : HasDerivAt q₁ (q₂ r) r) (hj₁ : HasDerivAt j₁ (j₂ r) r) :
    let σ := fun t => q t + 2 * j t / t
    HasDerivAt (fun t => t^2 * deriv σ t) (r^2 * q₂ r + 2 * r * (q₁ r + j₂ r)) r := by
  intro σ
  have hId := hasDerivAt_id' r
  have hRadial : (fun t => t^2 * deriv σ t) =ᶠ[𝓝 r]
      fun t => t^2 * q₁ t + 2 * (t * j₁ t - j t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact normalizedScreen_weightedDerivative ht (hq t ht) (hj t ht)
  apply (((hId.pow 2).mul hq₁).add (((hId.mul hj₁).sub (hj r hr)).const_mul 2)
    |>.congr_of_eventuallyEq hRadial).congr_deriv
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- A vanishing angular displacement at the tip and continuous radial
jets give the vanishing weighted optical derivative there. -/
theorem normalizedScreen_opticalDerivative_tip
    {q q₁ j j₁ : ℝ → ℝ}
    (hq : ∀ t > 0, HasDerivAt q (q₁ t) t) (hj : ∀ t > 0, HasDerivAt j (j₁ t) t)
    {qTip jTip : ℝ} (hq₁ : Tendsto q₁ (𝓝[>] 0) (𝓝 qTip))
    (hj₁ : Tendsto j₁ (𝓝[>] 0) (𝓝 jTip)) (hj₀ : Tendsto j (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => t^2 * deriv (fun u => q u + 2 * j u / u) t) (𝓝[>] 0) (𝓝 0) := by
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((hId.pow 2).mul hq₁).add (((hId.mul hj₁).sub hj₀).const_mul 2)
  apply (show Tendsto (fun t => t^2 * q₁ t + 2 * (t * j₁ t - j t)) (𝓝[>] 0) (𝓝 0) by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, mul_zero, add_zero] using h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (normalizedScreen_weightedDerivative ht (hq t ht) (hj t ht)).symm

theorem eq_of_deriv_eq_on_positive {f g : ℝ → ℝ}
    (hf : ∀ r > 0, DifferentiableAt ℝ f r) (hg : ∀ r > 0, DifferentiableAt ℝ g r)
    (he : ∀ r > 0, deriv f r = deriv g r) (r : ℝ) (hr : 0 < r) :
    f r - g r = f 1 - g 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun t ht => ((hf t ht).sub (hg t ht)).differentiableWithinAt)
    (fun t ht => by rw [deriv_sub (hf t ht) (hg t ht), he t ht, sub_self]; rfl)
    hr (mem_Ioi.mpr (zero_lt_one' ℝ))

/-- A second optical comparison with a master profile needs only the
vanishing of the radius-weighted strain and the master at the tip. -/
theorem tensorT_radiusStrain_eq_of_second_master {strain master : ℝ → ℝ}
    (hRead : ContinuousOn (fun r => r * strain r) (Ici 0))
    (hMaster₀ : Tendsto master (𝓝[>] 0) (𝓝 0))
    (hOpt : let F := fun r => r^2 * deriv strain r
     let G := fun r => r * master r
     ∀ r > 0, DifferentiableAt ℝ strain r ∧ DifferentiableAt ℝ G r ∧
       DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ (deriv G) r ∧ deriv F r = deriv (deriv G) r) :
    EqOn (tensorT (fun r => r * strain r)) master (Ioi 0) := by
  let F := fun r => r^2 * deriv strain r
  let G := fun r => r * master r
  let K := fun r => r^2 * strain r - G r
  let C := F 1 - deriv G 1
  have hConst (r : ℝ) (hr : 0 < r) : F r - deriv G r = C :=
    eq_of_deriv_eq_on_positive (fun t ht => (hOpt t ht).2.2.1)
      (fun t ht => (hOpt t ht).2.2.2.1) (fun t ht => (hOpt t ht).2.2.2.2) r hr
  have hK (r : ℝ) (hr : 0 < r) : HasDerivAt K (2 * (r * strain r) + C) r := by
    have hd := (((hasDerivAt_id' r).pow 2).mul (hOpt r hr).1.hasDerivAt).sub
      (hOpt r hr).2.1.hasDerivAt
    apply hd.congr_deriv
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply]
    change 2 * r * strain r + F r - deriv G r = _
    rw [add_sub_assoc, hConst r hr]
    ring
  have hRead₀ : Tendsto (fun r => r * strain r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((hRead 0 (mem_Ici.mpr (le_refl (0 : ℝ)))).mono Ioi_subset_Ici_self).tendsto
    simpa only [zero_mul] using h
  have hR : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hK₀ : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    convert hR.mul (hRead₀.sub hMaster₀) using 1
    · funext r
      simp only [K, G]
      ring
    · simp
  have hLim : Tendsto (fun r => deriv K r) (𝓝[>] 0) (𝓝 C) := by
    have he : (fun r => 2 * (r * strain r) + C) =ᶠ[𝓝[>] (0 : ℝ)] fun r => deriv K r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hK r hr).deriv.symm
    simpa only [mul_zero, zero_add] using ((hRead₀.const_mul 2).add_const C).congr' he
  have hC : HasDerivWithinAt K C (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0 : ℝ))
      (fun r hr => (hK r hr).differentiableAt.differentiableWithinAt)
      (by simpa only [ContinuousWithinAt, K, G, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
        sub_self] using hK₀) self_mem_nhdsWithin hLim
  have hSet : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext r
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le,h.ne'⟩⟩
  have hSlope : Tendsto (slope K 0) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun r => r * strain r - master r) (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa only [sub_self] using hRead₀.sub hMaster₀).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [slope_def_field]
    simp only [K, G, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_self, sub_zero]
    field_simp [hr.ne']
  have hZero : C = 0 := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp hC
    rw [hSet] at h
    exact tendsto_nhds_unique h hSlope
  exact tensorT_radiusStrain_eq_of_master hRead hK₀ (fun r hr => (hOpt r hr).1)
    (fun r hr => (hOpt r hr).2.1) fun r hr => sub_eq_zero.mp ((hConst r hr).trans hZero)

/-- Two regular optical strains with the same second weighted derivative
have the same full-ray Volterra read. Their constant difference in strain
cancels in the radius-weighted tensor primitive. -/
theorem tensorT_radiusStrain_eq_of_optical_eq
    {f g : ℝ → ℝ}
    (hf : ∀ r > 0, DifferentiableAt ℝ f r) (hg : ∀ r > 0, DifferentiableAt ℝ g r)
    (hF : ∀ r > 0, DifferentiableAt ℝ (fun t => t^2 * deriv f t) r)
    (hG : ∀ r > 0, DifferentiableAt ℝ (fun t => t^2 * deriv g t) r)
    (hOpt : ∀ r > 0, deriv (fun t => t^2 * deriv f t) r =
      deriv (fun t => t^2 * deriv g t) r)
    (hf₀ : Tendsto (fun t => t^2 * deriv f t) (𝓝[>] 0) (𝓝 0))
    (hg₀ : Tendsto (fun t => t^2 * deriv g t) (𝓝[>] 0) (𝓝 0))
    (hInt : ∀ r > 0, IntervalIntegrable (fun t => t * g t) volume 0 r) :
    EqOn (tensorT (fun t => t*f t)) (tensorT (fun t => t*g t)) (Ioi 0) := by
  let F (t : ℝ) := t^2 * deriv f t
  let G (t : ℝ) := t^2 * deriv g t
  have hConst : (fun t => F t - G t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => F 1 - G 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact eq_of_deriv_eq_on_positive hF hG hOpt t ht
  have h0 : F 1 - G 1 = 0 := by
    have hL : Tendsto (fun t => F t - G t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hf₀.sub hg₀
    exact tendsto_nhds_unique tendsto_const_nhds (hL.congr' hConst)
  have hDeriv (t : ℝ) (ht : 0 < t) : deriv f t = deriv g t := by
    have h := eq_of_deriv_eq_on_positive hF hG hOpt t ht
    change F t - G t = F 1 - G 1 at h
    rw [h0, sub_eq_zero] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 ht.ne') h
  let C := f 1 - g 1
  intro r hr
  change 0 < r at hr
  have he (t : ℝ) (ht : 0 ≤ t) : t*f t = t*g t + C*t := by
    rcases ht.eq_or_lt with ht | ht
    · rw [← ht]
      ring
    · have hh := eq_of_deriv_eq_on_positive hf hg hDeriv t ht
      change f t - g t = C at hh
      linear_combination t * hh
  have hI : (∫ t in 0..r, t*f t) = (∫ t in 0..r, t*g t) + C*(r^2/2) := by
    have hI₀ : IntervalIntegrable (fun t => C*t) volume 0 r :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 r
    rw [intervalIntegral.integral_congr (fun t ht => he t (by
      rw [uIcc_of_le hr.le] at ht
      exact ht.1)), intervalIntegral.integral_add (hInt r hr) hI₀,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [tensorT, tensorT, he r hr.le, hI]
  field_simp [hr.ne']
  ring


end QG.Scalar.Laboratory
