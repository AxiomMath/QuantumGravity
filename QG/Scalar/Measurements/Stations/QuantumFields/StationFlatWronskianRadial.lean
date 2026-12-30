import QG.Scalar.Measurements.NullFaces.Flux.StationFluxOdd

/-! Volterra differentiation and the finite radial boundary terms. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Interval Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem stationFlatWronskian_integrable_deriv {f : ℝ → ℝ} {R C : ℝ}
    (h : ∀ r ∈ Ioo 0 R, ‖deriv f r‖ ≤ C) :
    IntegrableOn (deriv f) (Ioc 0 R) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact volume.integrableOn_of_bounded
    (((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)
    (measurable_deriv f).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h))

private theorem stationFlatWronskian_tensor_data {f : ℝ → ℝ} {R C : ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (Icc 0 R))
    (hd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ f r)
    (h0 : f 0 = 0)
    (hb : ∀ r ∈ Ioc 0 R, ‖f r‖ ≤ C*r)
    (hdb : ∀ r ∈ Ioo 0 R, ‖deriv f r‖ ≤ C) :
    let g := tensorT f
    ContinuousOn g (Icc 0 R) ∧ g 0 = 0 ∧
    (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ g r ∧
      r * deriv g r + g r = r * deriv f r - f r) ∧
    IntegrableOn (deriv g) (Ioc 0 R) := by
  intro g
  let A (r : ℝ) := ∫ t in (0 : ℝ)..r, f t
  have hAi : ContinuousOn A (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hR.le]
      exact hf.integrableOn_Icc)
  have hA (r : ℝ) (hr : r ∈ Ioc 0 R) : ‖A r‖ ≤ C*r^2/2 := by
    have hInt : IntervalIntegrable (fun t : ℝ => C*t) volume 0 r :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le hr.1.le
      (g := fun t : ℝ => C*t) (ae_of_all _ fun t ht => hb t ⟨ht.1,ht.2.trans hr.2⟩) hInt
    rw [intervalIntegral.integral_const_mul,integral_id] at hbnd
    convert hbnd using 1; ring
  have hG (r : ℝ) (hr : r ∈ Ioc 0 R) : ‖g r‖ ≤ 2*C*r := by
    change ‖f r - (2/r)*A r‖ ≤ _
    calc
      _ ≤ ‖f r‖ + ‖(2/r)*A r‖ := norm_sub_le _ _
      _ ≤ C*r + (2/r)*(C*r^2/2) := by
        rw [norm_mul,show ‖(2 : ℝ)/r‖ = 2/r by rw [Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hr.1)] ]
        exact add_le_add (hb r hr) (mul_le_mul_of_nonneg_left (hA r hr) (div_nonneg (by norm_num) hr.1.le))
      _ = _ := by field_simp [hr.1.ne']; ring
  have hg₀ : g 0 = 0 := by simp [g,tensorT,h0]
  have hcont : ContinuousOn g (Icc 0 R) := by
    intro r hr
    rcases hr.1.eq_or_lt with he | hr₀
    · subst r
      rw [ContinuousWithinAt,hg₀]
      apply squeeze_zero_norm' (a := fun t => 2*C*t)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with ht₀ | ht'
        · rw [← ht₀,hg₀]; simp
        · exact hG t ⟨ht',ht.2⟩
      · simpa only [mul_zero,id_eq] using
          tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ => t) (𝓝[Icc 0 R] 0) (𝓝 0))
    · exact (hf r hr).sub (((continuousWithinAt_const.div continuousWithinAt_id hr₀.ne')).mul (hAi r hr))
  have hDer (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt g
      (deriv f r - (2/r)*f r + (2/r^2)*A r) r := by
    have hfi : IntervalIntegrable f volume 0 r :=
      (hf.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hm : StronglyMeasurableAtFilter f (𝓝 r) :=
      (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hAd : HasDerivAt A (f r) r :=
      intervalIntegral.integral_hasDerivAt_right hfi hm (hd r hr).continuousAt
    have hQ := (hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id' r) hr.1.ne'
    have hProd := hQ.mul hAd
    apply ((hd r hr).hasDerivAt.sub hProd).congr_deriv
    change deriv f r - (((0*r-2*1)/r^2)*A r+(2/r)*f r) = _
    ring
  refine ⟨hcont,hg₀,fun r hr => ⟨(hDer r hr).differentiableAt,?_⟩,?_⟩
  · rw [(hDer r hr).deriv]
    change r * _ + (f r - (2/r)*A r) = _
    field_simp [hr.1.ne']
    ring
  · apply stationFlatWronskian_integrable_deriv (C := 4*C)
    intro r hr
    rw [(hDer r hr).deriv]
    have hb' := hb r (Ioo_subset_Ioc_self hr)
    have hA' := hA r (Ioo_subset_Ioc_self hr)
    have h₁ : ‖(2/r)*f r‖ ≤ 2*C := by
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hr.1)]
      refine (mul_le_mul_of_nonneg_left hb' (div_nonneg (by norm_num) hr.1.le)).trans_eq ?_
      field_simp [hr.1.ne']
    have h₂ : ‖(2/r^2)*A r‖ ≤ C := by
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos hr.1))]
      refine (mul_le_mul_of_nonneg_left hA' (by positivity)).trans_eq ?_
      field_simp [hr.1.ne']
    linarith only [norm_add_le (deriv f r - (2/r)*f r) ((2/r^2)*A r),
      norm_sub_le (deriv f r) ((2/r)*f r),hdb r hr,h₁,h₂]

private theorem stationFlatWronskian_tensor_eq {s t : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hs : ContinuousOn s (Icc 0 R)) (ht : ContinuousOn t (Icc 0 R))
    (hsd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ s r)
    (htd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ t r)
    (hu : ContinuousOn (tensorT s) (Icc 0 R)) (hv : ContinuousOn (tensorT t) (Icc 0 R))
    (hu₀ : tensorT s 0 = 0) (hv₀ : tensorT t 0 = 0) (huR : tensorT s R = 0)
    (hud : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (tensorT s) r ∧
      r * deriv (tensorT s) r + tensorT s r = r * deriv s r - s r)
    (hvd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (tensorT t) r ∧
      r * deriv (tensorT t) r + tensorT t r = r * deriv t r - t r)
    (hi : IntegrableOn (deriv (tensorT t)) (Ioc 0 R))
    (hw : IntegrableOn (fun r => s r * deriv t r - deriv s r * t r) (Ioc 0 R)) :
    (∫ r in Ioc 0 R, s r * deriv t r - deriv s r * t r) =
      s R * tensorT t R + 2 * (∫ r in Ioc 0 R, deriv (tensorT t) r * tensorT s r) := by
  let u := tensorT s
  let v := tensorT t
  let W (r : ℝ) := s r * deriv t r - deriv s r * t r
  let B (r : ℝ) := s r * v r - t r * u r - v r * u r
  have hB : ContinuousOn B (Icc 0 R) := ((hs.mul hv).sub (ht.mul hu)).sub (hv.mul hu)
  have hB₀ : B 0 = 0 := by simp [B,u,v,hu₀,hv₀]
  have hBR : B R = s R * v R := by simp [B,u,huR]
  have hD (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt B (W r - 2*(deriv v r*u r)) r := by
    obtain ⟨hu',Hu⟩ := hud r hr
    obtain ⟨hv',Hv⟩ := hvd r hr
    apply (((hsd r hr).hasDerivAt.fun_mul hv'.hasDerivAt).sub
      ((htd r hr).hasDerivAt.fun_mul hu'.hasDerivAt)).sub
      (hv'.hasDerivAt.fun_mul hu'.hasDerivAt) |>.congr_deriv
    change _ = s r * deriv t r - deriv s r * t r - 2*(deriv v r*u r)
    change r * deriv u r + u r = r * deriv s r - s r at Hu
    change r * deriv v r + v r = r * deriv t r - t r at Hv
    apply mul_left_cancel₀ hr.1.ne'
    linear_combination -(t r + v r) * Hu + (s r + u r) * Hv
  have hi' : IntegrableOn (fun r => deriv v r*u r) (Ioc 0 R) :=
    hi.mul_continuousOn_of_subset hu measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 hi'
  have hW := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 hw
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hD
    (hW.sub (hI.const_mul 2))
    ((hB 0 ⟨le_rfl,hR.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Icc_self))))
    ((hB R ⟨hR.le,le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hR) Ioo_subset_Icc_self))))
  rw [intervalIntegral.integral_sub hW (hI.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le,hB₀,hBR,sub_zero] at hFTC
  exact sub_eq_iff_eq_add.mp hFTC

end QG.Scalar.Laboratory
