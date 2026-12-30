import QG.Scalar.Measurements.Area.Traces.Limits
import QG.Scalar.Measurements.Area.Traces.TensorTrace

/-! The adjoint tensor test has no tail when its integral vanishes.
The derivative of the boundary term only sees values of the strain
through its continuous primitive at the tip. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Cone Barriers
open private conePrimitive conePrimitive_zero_below smoothList_mode_data smoothList_band_order
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private matchedTensorProfile_eq_primitive from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFlux

variable {f g : ℝ → ℝ}

private def boundaryValue (f g : ℝ → ℝ) (t : ℝ) :=
  f t * g t - 2 * f t / t * conePrimitive g t +
    2 * conePrimitive f t / t^2 * conePrimitive g t

private theorem primitive_deriv (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (conePrimitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hf.mono Ioi_subset_Ici_self) t ht)
    (hf.continuousAt (Ici_mem_nhds ht))

set_option maxHeartbeats 900000 in
private theorem boundary_deriv (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f t) (hg : Test g) :
    HasDerivAt (boundaryValue f g)
      (deriv (tensorT f) t * tensorT g t + f t * deriv g t) t := by
  have h₁ := hd.hasDerivAt
  have h₂ := (hg.smooth.differentiable (by simp) t).hasDerivAt
  have h₃ := primitive_deriv hf ht
  have h₄ := primitive_deriv hg.smooth.continuous.continuousOn ht
  have hi := hasDerivAt_id' t
  have hT := h₁.sub (((hasDerivAt_const t (2:ℝ)).fun_div hi ht.ne').mul h₃)
  have hT' : deriv (tensorT f) t = _ := hT.deriv
  have h := ((h₁.mul h₂).sub (((h₁.const_mul 2).fun_div hi ht.ne').mul h₄)).add
    (((h₃.const_mul 2).fun_div (hi.pow 2) (pow_ne_zero _ ht.ne')).mul h₄)
  apply h.congr_deriv
  rw [hT']
  change _ = _ * (g t - 2/t * conePrimitive g t) + _
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [ht.ne']
  ring

theorem tensor_test (hf : ContinuousOn f (Ici 0)) (hd : ∀ t > 0, DifferentiableAt ℝ f t)
    (hg : Test g) (hz : (∫ t, g t) = 0)
    (hF : IntegrableOn (fun t => deriv (tensorT f) t * tensorT g t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), deriv (tensorT f) t * tensorT g t) = -(∫ t, f t * deriv g t) := by
  obtain ⟨J,_,hJ⟩ := hg.band ⟨2,1,by norm_num⟩
  obtain ⟨ha,hb⟩ := smoothList_band_order J
  have hga (t : ℝ) (ht : t ≤ J.A) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht.not_gt (hJ h).1
  have hLeft (t : ℝ) (ht : t ≤ J.A) : boundaryValue f g t = 0 := by
    simp only [boundaryValue,hga t ht,conePrimitive_zero_below ha.le hga ht,
      mul_zero,sub_zero,add_zero]
  have hc : ContinuousWithinAt (boundaryValue f g) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with t ht
    exact hLeft t ht.le
  have hRight : Tendsto (boundaryValue f g) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop J.B] with t ht
    have ht' : 0 < t := ha.trans (hb.trans_le ht)
    have ht₀ : g t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht.not_gt (hJ h).2
    have hp : conePrimitive g t = 0 := by
      rw [conePrimitive,intervalIntegral.integral_of_le ht'.le]
      refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) hz
      intro s hs
      exact image_eq_zero_of_notMem_tsupport fun h =>
        hs ⟨ha.trans (hJ h).1,(hJ h).2.le.trans ht⟩
    simp [boundaryValue,ht₀,hp]
  have hi := hg.derivative.integrable_mul (hf.mono Ioi_subset_Ici_self)
  have hi' : IntegrableOn (fun t => f t * deriv g t) (Ioi 0) := hi.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f' := fun t =>
    deriv (tensorT f) t * tensorT g t + f t * deriv g t)
    hc (fun t ht => boundary_deriv hf ht (hd t ht) hg) (hF.add hi') hRight
  have hs : (∫ t in Ioi (0 : ℝ), f t * deriv g t) = ∫ t, f t * deriv g t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [image_eq_zero_of_notMem_tsupport (f := deriv g) fun h => ht (hg.derivative.positive h)]
  rw [integral_add hF hi',hs,hLeft 0 ha.le,sub_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable {c : Constants} {I : Band} {j : ModeIndex}

theorem tensor_flux_test {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (hj : j.type ≠ .scalar)
    (hg : Test g) (hz' : (∫ t,g t) = 0)
    (hi : IntegrableOn (fun t => deriv (Canonical.FlatCone.profile c modes z U j) t *
      tensorT g t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ),deriv (Canonical.FlatCone.profile c modes z U j) t * tensorT g t) =
      -(∫ t,t * matchedScreenStrain c modes z U j t * deriv g t) := by
  rw [matchedTensorProfile_eq_primitive c modes z U hj] at hi ⊢
  exact tensor_test (matchedSky_tensorRadiusStrain_continuousOn hz hU modes j)
    (fun t ht => differentiableAt_id.mul
      (tensorHarmonic_weightedStrain_hasDerivAt hz hU modes j ht).1) hg hz' hi

theorem tensor_test_unique {Y : Profile} (hY : smoothList Y I.range) (j : ModeIndex)
    (hf : ContinuousOn f (Ici 0)) (hz : f 0 = 0)
    (htip : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 0))
    (h : ∀ g, Test g → (∫ t, g t) = 0 → (∫ r,f r * deriv g r) = ∫ r,Y j r * deriv g r) :
    ∀ t > 0, f t = Y j t := by
  obtain ⟨hC,hA,_⟩ := smoothList_mode_data hY j
  have ha : 0 < I.A := sub_pos.mpr I.inside.2
  have hD : ContinuousOn (fun t => f t - Y j t) (Ici 0) := hf.sub hC.continuous.continuousOn
  obtain ⟨A,B,hAB⟩ := weak_affine (hD.mono Ioi_subset_Ici_self) (by
    intro g hg hm
    simp_rw [sub_mul]
    rw [integral_sub (hg.derivative.integrable_mul (hf.mono Ioi_subset_Ici_self))
      (hg.derivative.integrable_mul hC.continuous.continuousOn),h g hg hm,sub_self])
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : (fun t => f t) =ᶠ[𝓝[>] 0] fun t => A + B*t := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ha)] with t ht hta
    simpa only [hA t hta.le,sub_zero] using hAB t ht
  have hl := ((hf 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto.congr' he
  have h₀ := tendsto_nhds_unique hl ((ht.const_mul B).const_add A)
  simp only [hz,mul_zero,add_zero] at h₀
  subst A
  have hl' : (fun t => f t / t) =ᶠ[𝓝[>] 0] fun _ => B := by
    filter_upwards [self_mem_nhdsWithin,he] with t ht he'
    rw [he',zero_add,mul_div_cancel_right₀ _ (show 0 < t from ht).ne']
  have h₁ := tendsto_nhds_unique (htip.congr' hl') tendsto_const_nhds
  intro t ht
  exact sub_eq_zero.mp (by simpa only [← h₁,zero_mul,zero_add] using hAB t ht)

end QG.Scalar.Measurements.Area.Sky
