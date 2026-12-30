import QG.Geometry.Constraints.NewtonSurface
import QG.Scalar.Measurements.Area.Focusing.FlatConeSynthesis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import QG.Scalar.Measurements.Area.Focusing.FlatConeRegularRadial
import QG.Geometry.Constraints.FluxLimit
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Scalar symplectic flux on the matched flat cone.

The spherical plane average satisfies the radial wave equation. For annular
Fourier probes the derivative along the cone is determined at the physical
Cauchy mark by characteristic transport. The compact monopole pairing reduces to
integration by parts followed by the change from Cauchy radius to cone radius.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Interval Pointwise
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null QG.Geometry

set_option maxHeartbeats 200000

private def plane (k x : Space3) : ℂ := cis ⟪k,x⟫_ℝ

private def phaseSlope (k : Space3) (n : Angle) : ℂ :=
  Complex.I * (⟪k,n.val⟫_ℝ : ℂ)

private def sphereMoment (m : ℕ) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, phaseSlope k n ^ m * plane k (r • n.val) ∂solid

private theorem plane_continuous (k : Space3) : Continuous (plane k) := by
  unfold plane cis
  fun_prop

private theorem plane_norm (k x : Space3) : ‖plane k x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem sphereMoment_hasDeriv (m : ℕ) (k : Space3) (r : ℝ) :
    HasDerivAt (sphereMoment m k) (sphereMoment (m+1) k r) r := by
  let F (r : ℝ) (n : Angle) := phaseSlope k n ^ m * plane k (r • n.val)
  let D (r : ℝ) (n : Angle) := phaseSlope k n ^ (m+1) * plane k (r • n.val)
  have hslope : Continuous (phaseSlope k) := by
    unfold phaseSlope
    fun_prop
  have hp (r : ℝ) : Continuous (fun n : Angle => plane k (r • n.val)) :=
    (plane_continuous k).comp (by fun_prop : Continuous (fun n : Angle => r • n.val))
  have hf (r : ℝ) : Continuous (F r) := (hslope.pow _).mul (hp r)
  have hd (r : ℝ) : Continuous (D r) := (hslope.pow _).mul (hp r)
  have hsolid : IsFiniteMeasure solid := by unfold solid; infer_instance
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := solid)
    (F := F) (F' := D) (bound := fun _ => ‖k‖ ^ (m+1))
    (univ_mem) (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd r).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · exact ae_of_all _ fun n t _ => by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      have hk : ‖phaseSlope k n‖ ≤ ‖k‖ := by
        simpa [phaseSlope, hn, Real.norm_eq_abs] using abs_real_inner_le_norm k n.val
      simpa [D, norm_mul, plane_norm] using pow_le_pow_left₀ (norm_nonneg _) hk (m+1)
  · exact ae_of_all _ fun n t _ => by
      have h := (QG.Scalar.Barriers.hasDerivAt_cis ⟪k,n.val⟫_ℝ t).const_mul (phaseSlope k n ^ m)
      simpa only [F, D, plane, phaseSlope, inner_smul_right, RCLike.ofReal_real_eq_id,
        id_eq, mul_comm, pow_succ, mul_assoc, mul_left_comm] using h

private theorem plane_contDiff (k : Space3) : ContDiff ℝ 1 (plane k) := by
  unfold plane cis
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ k).contDiff)).cexp

private theorem plane_fderiv_axis (k : Space3) (i : Axis) (x : Space3) :
    fderiv ℝ (plane k) x (axis i) = (Complex.I * (k i : ℂ)) * plane k x := by
  have h := ((QG.Scalar.Barriers.hasDerivAt_cis 1 ⟪k,x⟫_ℝ).hasFDerivAt.comp x
      ((innerSL ℝ k).hasFDerivAt (x := x)))
  have hfun : ((fun t => cis (1 * t)) ∘ inner ℝ k) = plane k := by
    funext y
    simp [plane]
  rw [hfun] at h
  rw [h.fderiv]
  have he : ⟪k, axis i⟫_ℝ = k i := by simp [axis, EuclideanSpace.inner_single_right]
  simp [ContinuousLinearMap.comp_apply, he, Complex.real_smul, plane]
  ring

private theorem spherePhase_divergence (k : Space3) {r : ℝ} (hr : 0 < r) :
    (r : ℂ)^2 * sphereMoment 1 k r =
      (-(‖k‖ : ℂ)^2) * ∫ x in Metric.ball (0 : Space3) r, plane k x := by
  let V (i : Axis) (x : Space3) := (Complex.I * (k i : ℂ)) * plane k x
  have hs (i : Axis) : ContDiff ℝ 1 (V i) := contDiff_const.mul (plane_contDiff k)
  have hD (i : Axis) (x : Space3) :
      fderiv ℝ (V i) x (axis i) = (Complex.I * (k i : ℂ)) ^ 2 * plane k x := by
    rw [show V i = fun y => (Complex.I * (k i : ℂ)) * plane k y from rfl,
      fderiv_const_mul ((plane_contDiff k).differentiable (by decide) x)]
    rw [smul_apply, smul_eq_mul, plane_fderiv_axis]
    ring
  have hdiv (x : Space3) :
      ∑ i, fderiv ℝ (V i) x (axis i) = (-(‖k‖ : ℂ)^2) * plane k x := by
    simp_rw [hD, mul_pow, Complex.I_sq, neg_one_mul, ← Finset.sum_mul, Finset.sum_neg_distrib,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hnormal (n : Angle) :
      ∑ i, (n.val i : ℂ) * V i (r • n.val) = phaseSlope k n ^ 1 * plane k (r • n.val) := by
    simp only [V, phaseSlope, pow_one, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hInt : IntegrableOn (plane k) (Metric.ball (0 : Space3) r) :=
    ((plane_continuous k).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space3) r)).mono_set Metric.ball_subset_closedBall
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hAng : Integrable (fun n : Angle => phaseSlope k n ^ 1 * plane k (r • n.val)) solid := by
    have h : Continuous (fun n : Angle => phaseSlope k n ^ 1 * plane k (r • n.val)) := by
      unfold phaseSlope plane cis
      fun_prop
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hproj (J : ℂ →L[ℝ] ℝ) :
      J ((r : ℂ)^2 * sphereMoment 1 k r) =
        J ((-(‖k‖ : ℂ)^2) * ∫ x in Metric.ball (0 : Space3) r, plane k x) := by
    rw [sphereMoment, ← integral_const_mul, ← integral_const_mul,
      ← J.integral_comp_comm (hAng.const_mul _), ← J.integral_comp_comm (hInt.const_mul _)]
    let T : Vector3 := fun i x => J (V i x)
    have hT : Current T := fun i => J.contDiff.comp (hs i)
    have hLeft : (∫ x in Metric.ball (0 : Space3) r, J ((-(‖k‖ : ℂ)^2) * plane k x)) =
        ∫ x in Metric.ball (0 : Space3) r, divergence T x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x _
      change J ((-(‖k‖ : ℂ)^2) * plane k x) = divergence T x
      rw [← hdiv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        have he := (J.hasFDerivAt.comp x ((hs i).differentiable (by decide) x).hasFDerivAt).fderiv
        change J (fderiv ℝ (V i) x (axis i)) = fderiv ℝ (J ∘ V i) x (axis i)
        rw [he, ContinuousLinearMap.comp_apply]
    rw [hLeft, divergence_ball_local hT hr]
    unfold surfaceFlux
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      change J ((r : ℂ)^2 * (phaseSlope k n ^ 1 * plane k (r • n.val))) =
        r ^ 2 * ∑ i, n.val i * J (V i (r • n.val))
      simp only [← hnormal, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul,
        map_sum, smul_eq_mul]
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)

private theorem polar_complex {f : Space3 → ℂ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2 * ∫ n : Angle, f (r • n.val) ∂solid := by
  have hm := MeasurePreserving.symm (homeomorphUnitSphereProd Space3).toMeasurableEquiv
    (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp [Space3]
  rw [hd] at hm
  let F := fun z : Angle × Ioi (0 : ℝ) => f (z.2.val • z.1.val)
  have hi : Integrable F (solid.prod (Measure.volumeIoiPow 2)) := by
    have hsub := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Space3)).compl).mp hf.integrableOn
    exact (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := f ∘ Subtype.val)).mpr hsub
  have he : (∫ z, F z ∂solid.prod (Measure.volumeIoiPow 2)) = ∫ x, f x := by
    have eq := hm.integral_comp' (fun x => f x.val)
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at eq
    exact eq
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  rw [← he, integral_prod_symm _ hi]
  unfold F
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • ∫ n : Angle, f (r • n.val) ∂solid)]
  simp [NNReal.smul_def, max_eq_left (sq_nonneg _), Complex.real_smul]

private theorem spherePhase_ball (k : Space3) {r : ℝ} (hr : 0 < r) :
    (∫ x in Metric.ball (0 : Space3) r, plane k x) =
      ∫ u in 0..r, (u : ℂ)^2 * sphereMoment 0 k u := by
  let K := Metric.ball (0 : Space3) r
  have hi : Integrable (K.indicator (plane k)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact ((plane_continuous k).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space3) r)).mono_set Metric.ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball, polar_complex hi, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo]
  have h (u : ℝ) (hu : 0 < u) :
      (∫ n : Angle, K.indicator (plane k) (u • n.val) ∂solid) =
        (Iio r).indicator (sphereMoment 0 k) u := by
    have hn (n : Angle) : u • n.val ∈ K ↔ u < r := by
      have hn' := mem_sphere_zero_iff_norm.mp n.property
      simp [K, norm_smul, Real.norm_of_nonneg hu.le, hn']
    by_cases hu' : u < r
    · simp [sphereMoment, hn, hu']
    · simp [hn, hu']
  calc
    _ = ∫ u in Ioi (0 : ℝ), (Iio r).indicator (fun u => (u : ℂ)^2 * sphereMoment 0 k u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [h u hu, indicator_mul_right]
    _ = _ := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      rw [inter_comm, Ioi_inter_Iio]

private def skyAntipode (n : Angle) : Angle :=
  ⟨-n.val, by simpa only [mem_sphere_iff_norm, sub_zero, norm_neg] using n.property⟩

private def skyAntipodeEquiv : Angle ≃ᵐ Angle where
  toFun := skyAntipode
  invFun := skyAntipode
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)
  measurable_toFun := measurable_subtype_coe.neg.subtype_mk
  measurable_invFun := measurable_subtype_coe.neg.subtype_mk

private theorem skyAntipode_preserving : MeasurePreserving skyAntipodeEquiv solid solid := by
  refine ⟨skyAntipodeEquiv.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply skyAntipodeEquiv.measurable hs, solid,
    Measure.toSphere_apply' _ (skyAntipodeEquiv.measurable hs), Measure.toSphere_apply' _ hs]
  let S : Set Space3 := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (skyAntipodeEquiv ⁻¹' s)) =
      (fun x : Space3 => -x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact Set.mem_smul.mpr ⟨r, hr, -(n.val), ⟨skyAntipode n, hn, rfl⟩, smul_neg r n.val⟩
    · intro hx
      change -x ∈ S at hx
      obtain ⟨r, hr, _, ⟨n, hn, rfl⟩, h⟩ := Set.mem_smul.mp hx
      have he := congrArg Neg.neg h
      rw [neg_neg, ← smul_neg] at he
      refine Set.mem_smul.mpr ⟨r, hr, -n.val, ⟨skyAntipode n, ?_, rfl⟩, he⟩
      change skyAntipode (skyAntipode n) ∈ s
      have hN : skyAntipode (skyAntipode n) = n := Subtype.ext (neg_neg n.val)
      simpa only [hN] using hn
  rw [he]
  change _ * volume ((Homeomorph.neg Space3) ⁻¹' S) = _
  rw [← (Homeomorph.neg Space3).measurableEmbedding.map_apply]
  exact congrArg (_ * ·) (congrArg (fun μ : Measure Space3 => μ S)
    (Measure.measurePreserving_neg (volume : Measure Space3)).map_eq)

private theorem sphereMoment_zero_even (k : Space3) : Function.Even (sphereMoment 0 k) := by
  intro r
  have h := skyAntipode_preserving.integral_comp' (fun n => plane k (r • n.val))
  change (∫ n : Angle, plane k (r • -n.val) ∂solid) =
    (∫ n : Angle, plane k (r • n.val) ∂solid) at h
  simpa only [smul_neg, neg_smul, sphereMoment, pow_zero, one_mul] using h

private def radialPlane (k : Space3) (r : ℝ) : ℂ :=
  (r : ℂ) * sphereMoment 0 k r

private def radialPlaneD (k : Space3) (r : ℝ) : ℂ :=
  sphereMoment 0 k r + (r : ℂ) * sphereMoment 1 k r

private theorem radialPlane_hasDeriv (k : Space3) (r : ℝ) :
    HasDerivAt (radialPlane k) (radialPlaneD k r) r := by
  have h := (hasDerivAt_id' r).ofReal_comp.mul (sphereMoment_hasDeriv 0 k r)
  change HasDerivAt (radialPlane k) _ r at h
  simpa only [radialPlaneD, Nat.zero_add, Complex.ofReal_one, one_mul] using h

private theorem radialPlaneD_hasDeriv (k : Space3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPlaneD k) (-(‖k‖ : ℂ)^2 * radialPlane k r) r := by
  let f (u : ℝ) := (u : ℂ)^2 * sphereMoment 0 k u
  have hf : Continuous f :=
    ((Complex.continuous_ofReal.comp continuous_id).pow _).mul
      (continuous_iff_continuousAt.mpr fun u => (sphereMoment_hasDeriv 0 k u).continuousAt)
  have hA : HasDerivAt (fun t : ℝ => (t : ℂ)^2 * sphereMoment 1 k t)
      ((r : ℂ)^2 * sphereMoment 2 k r + 2 * (r : ℂ) * sphereMoment 1 k r) r := by
    have h := ((hasDerivAt_id' r).ofReal_comp.pow 2).mul (sphereMoment_hasDeriv 1 k r)
    change HasDerivAt (fun t : ℝ => (t : ℂ)^2 * sphereMoment 1 k t) _ r at h
    apply h.congr_deriv
    norm_num
    ring
  have hB : HasDerivAt (fun r => -(‖k‖ : ℂ)^2 * ∫ t in 0..r, f t)
      (-(‖k‖ : ℂ)^2 * f r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul _
  have he : (fun t : ℝ => (t : ℂ)^2 * sphereMoment 1 k t) =ᶠ[𝓝 r]
      (fun u => -(‖k‖ : ℂ)^2 * ∫ t in 0..u, f t) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    dsimp only [f]
    rw [spherePhase_divergence k hu, spherePhase_ball k hu]
  have heq := hA.deriv.symm.trans (he.deriv_eq.trans hB.deriv)
  have h := (sphereMoment_hasDeriv 0 k r).add
    ((hasDerivAt_id' r).ofReal_comp.mul (sphereMoment_hasDeriv 1 k r))
  apply h.congr_deriv
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  apply mul_left_cancel₀ hne
  unfold radialPlane
  dsimp only [f] at heq
  simp only [Nat.zero_add, Complex.ofReal_one, one_mul]
  linear_combination heq

private theorem radialPlane_odd (k : Space3) : Function.Odd (radialPlane k) := by
  intro r
  rw [radialPlane, Complex.ofReal_neg, sphereMoment_zero_even, neg_mul, radialPlane]

private theorem radialPlaneD_even (k : Space3) : Function.Even (radialPlaneD k) := by
  intro r
  have h := deriv_comp_neg (radialPlane k) r
  rw [show (fun x => radialPlane k (-x)) = -radialPlane k from funext (radialPlane_odd k), deriv.neg,
    (radialPlane_hasDeriv k r).deriv, (radialPlane_hasDeriv k (-r)).deriv] at h
  exact neg_injective h.symm

private theorem radialPlaneD_hasDeriv_neg (k : Space3) {r : ℝ} (hr : r < 0) :
    HasDerivAt (radialPlaneD k) (-(‖k‖ : ℂ)^2 * radialPlane k r) r := by
  have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id' r).neg
  have h := (radialPlaneD_hasDeriv k (neg_pos.mpr hr)).scomp r hNeg
  change HasDerivAt (fun t => radialPlaneD k (-t)) _ r at h
  rw [show (fun t => radialPlaneD k (-t)) = radialPlaneD k from funext (radialPlaneD_even k)] at h
  convert h using 1
  simp only [neg_smul, one_smul]
  rw [radialPlane_odd k r, mul_neg, neg_neg]

private def radialCharacteristic (k : Space3) (r : ℝ) : ℂ :=
  radialPlaneD k r + (Complex.I * (‖k‖ : ℂ)) * radialPlane k r

private theorem radialCharacteristic_const (k : Space3) (r s : ℝ) :
    cis (-‖k‖ * r) * radialCharacteristic k r =
      cis (-‖k‖ * s) * radialCharacteristic k s := by
  let F (t : ℝ) := cis (-‖k‖ * t) * radialCharacteristic k t
  have hc : Continuous F := by
    have hP : Continuous (radialPlane k) := continuous_iff_continuousAt.mpr fun t =>
      (radialPlane_hasDeriv k t).continuousAt
    have hD : Continuous (radialPlaneD k) := by
      unfold radialPlaneD
      exact (continuous_iff_continuousAt.mpr fun t => (sphereMoment_hasDeriv 0 k t).continuousAt).add
        (Complex.continuous_ofReal.mul
          (continuous_iff_continuousAt.mpr fun t => (sphereMoment_hasDeriv 1 k t).continuousAt))
    unfold F radialCharacteristic
    exact (by unfold cis; fun_prop : Continuous fun t : ℝ => cis (-‖k‖ * t)).mul (hD.add (continuous_const.mul hP))
  have hD (t : ℝ) (ht : t ≠ 0) : HasDerivAt F 0 t := by
    have hp := ht.lt_or_gt.elim (radialPlaneD_hasDeriv_neg k) (radialPlaneD_hasDeriv k)
    have h := (QG.Scalar.Barriers.hasDerivAt_cis (-‖k‖) t).mul
      (hp.add ((radialPlane_hasDeriv k t).const_mul (Complex.I * (‖k‖ : ℂ))))
    apply h.congr_deriv
    simp only [Pi.add_apply, Complex.ofReal_neg]
    linear_combination - (‖k‖ : ℂ)^2 * cis (-‖k‖ * t) * radialPlane k t * Complex.I_sq
  have hp := isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (0 : ℝ)).isPreconnected
    (f := F) (g := fun _ : ℝ => F 1)
    (fun t ht => (hD t (ne_of_gt ht)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun t ht => by rw [(hD t (ne_of_gt ht)).deriv, deriv_const])
    (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one) rfl
  have hn := isOpen_Iio.eqOn_of_deriv_eq (convex_Iio (0 : ℝ)).isPreconnected
    (f := F) (g := fun _ : ℝ => F (-1))
    (fun t ht => (hD t (ne_of_lt ht)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun t ht => by rw [(hD t (ne_of_lt ht)).deriv, deriv_const])
    (show (-1 : ℝ) ∈ Iio 0 from mem_Iio.mpr neg_one_lt_zero) rfl
  have hp' := hp.closure hc continuous_const
  have hn' := hn.closure hc continuous_const
  rw [closure_Ioi] at hp'
  rw [closure_Iio] at hn'
  have h (t : ℝ) : F t = F 0 :=
    (le_total 0 t).elim
      (fun ht => (hp' ht).trans (hp' (mem_Ici.mpr (le_refl 0))).symm)
      (fun ht => (hn' ht).trans (hn' (mem_Iic.mpr (le_refl 0))).symm)
  exact (h r).trans (h s).symm

private theorem cis_add_arg (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

/-- The outgoing characteristic derivative of a regular degree-zero plane
projection is transported exactly from the mark to the past cone. -/
private theorem radialPlane_cone_deriv (k : Space3) (T r : ℝ) :
    HasDerivAt (fun t => cis (-‖k‖ * (T - t)) * radialPlane k t)
      (radialCharacteristic k (2 * r - T)) r := by
  have hphase (t : ℝ) : cis (-‖k‖ * (T - t)) = cis (-‖k‖ * T) * cis (‖k‖ * t) := by
    rw [← cis_add_arg]
    congr 1
    ring
  simp_rw [hphase]
  have h := (((QG.Scalar.Barriers.hasDerivAt_cis ‖k‖ r).const_mul
      (cis (-‖k‖ * T))).mul (radialPlane_hasDeriv k r))
  apply h.congr_deriv
  have he := radialCharacteristic_const k r (2*r-T)
  have hunit : cis (‖k‖ * (2 * r - T)) * cis (-‖k‖ * (2 * r - T)) = 1 := by
    rw [← cis_add_arg, show ‖k‖ * (2 * r - T) + -‖k‖ * (2 * r - T) = 0 by ring]
    simp [cis]
  calc
    _ = cis (‖k‖ * (2 * r - T)) * (cis (-‖k‖ * r) * radialCharacteristic k r) := by
      have hh : cis (‖k‖ * (2 * r - T)) * cis (-‖k‖ * r) =
          cis (-‖k‖ * T) * cis (‖k‖ * r) := by
        rw [← cis_add_arg, ← cis_add_arg]
        congr 1
        ring
      rw [← mul_assoc (cis (‖k‖ * (2 * r - T))), hh]
      unfold radialCharacteristic
      ring
    _ = radialCharacteristic k (2 * r - T) := by rw [he, ← mul_assoc, hunit, one_mul]

private theorem phaseSlope_le (k : Space3) (n : Angle) : ‖phaseSlope k n‖ ≤ ‖k‖ := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  simpa [phaseSlope, hn, Real.norm_eq_abs] using abs_real_inner_le_norm k n.val

private theorem continuous_sphereMoment (m : ℕ) :
    Continuous (fun p : Space3 × ℝ => sphereMoment m p.1 p.2) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let F (p : Space3 × ℝ) (n : Angle) := phaseSlope p.1 n ^ m * plane p.1 (p.2 • n.val)
  have pc (p : Space3 × ℝ) : Continuous (F p) := by unfold F phaseSlope plane cis; fun_prop
  have nc (n : Angle) : Continuous (fun p => F p n) := by unfold F phaseSlope plane cis; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (‖p.1‖ + 1) ^ m)
    (Eventually.of_forall fun q => (pc q).aestronglyMeasurable) _ (integrable_const _)
    (ae_of_all _ fun n => (nc n).continuousAt)
  have hc : Continuous (fun p : Space3 × ℝ => ‖p.1‖) := continuous_fst.norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (lt_add_one ‖p.1‖)] with q hq
  exact ae_of_all _ fun n => by
    simpa [F, plane_norm, norm_mul] using pow_le_pow_left₀ (norm_nonneg _)
      ((phaseSlope_le q.1 n).trans hq.le) m

private theorem sphereMoment_bound (m : ℕ) (k : Space3) (r : ℝ) :
    ‖sphereMoment m k r‖ ≤ ‖k‖ ^ m * solid.real univ := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun n => by
    simpa [plane_norm, norm_mul] using pow_le_pow_left₀ (norm_nonneg _) (phaseSlope_le k n) m

private def annularScalar (c : Constants) (z : Amp) (k : Space3) : ℂ :=
  toEnergy c z k sc / (Real.sqrt 2 * ‖k‖ : ℝ)

private theorem annularScalar_cutoff (c : Constants) {z : Amp} (hz : Annular z) :
    Continuous (annularScalar c z) ∧
      ∃ b > (0 : ℝ), ∀ k, b < ‖k‖ → annularScalar c z k = 0 := by
  obtain ⟨_, hz, a, b, ha, hab, hzero⟩ := hz
  have h (k : Space3) (hk : ‖k‖ ∉ Icc a b) : annularScalar c z k = 0 := by
    simp [annularScalar, toEnergy, weightedAmp, hzero k hk]
  refine ⟨continuous_iff_continuousAt.mpr fun k => ?_, b, ha.trans hab, fun k hk =>
    h k fun hm => hk.not_ge hm.2⟩
  by_cases hk : k = 0
  · subst k
    have he : annularScalar c z =ᶠ[𝓝 (0 : Space3)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with k hk
      exact h k (fun hm => (mem_ball_zero_iff.mp hk).not_ge hm.1)
    exact continuousAt_const.congr he.symm
  · have hp : Continuous (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) := by fun_prop
    have hq : Continuous (fun k : Space3 => (Real.sqrt 2 * ‖k‖ : ℝ)) := by fun_prop
    unfold annularScalar toEnergy weightedAmp
    simp only [Pi.smul_apply, Complex.real_smul]
    exact (hp.mul (hz sc 0).continuous).continuousAt.div
      (Complex.continuous_ofReal.comp hq).continuousAt
      (Complex.ofReal_ne_zero.mpr (by positivity [norm_pos_iff.mpr hk]))

private theorem integrable_of_support_ball {f : Space3 → ℂ} (hf : Continuous f)
    {b : ℝ} (hz : ∀ k, b < ‖k‖ → f k = 0) : Integrable f := by
  exact hf.integrable_of_hasCompactSupport <| HasCompactSupport.intro
    (isCompact_closedBall (0 : Space3) b) fun k hk => hz k (by simpa using hk)

private def phaseTime (k : Space3) (t : ℝ) : ℂ := cis (-‖k‖ * t)

private theorem phaseTime_norm (k : Space3) (t : ℝ) : ‖phaseTime k t‖ = 1 :=
  QG.Scalar.Barriers.norm_cis _

private theorem phaseTime_continuous : Continuous (fun p : Space3 × ℝ => phaseTime p.1 p.2) := by
  unfold phaseTime cis
  fun_prop

private theorem continuous_spatial_slice {F : Space3 × ℝ → ℂ} (hF : Continuous F) (t : ℝ) :
    Continuous (fun k : Space3 => F (k, t)) :=
  Continuous.comp' (f := fun k : Space3 => (k, t)) (g := F) hF
    (continuous_id.prodMk (show Continuous (fun _ : Space3 => t) from continuous_const))

private theorem freeFlight_scalar_spectrum (c : Constants) (z : Amp) (s : ℝ) (k : Space3) :
    freeFlight s (toEnergy c z) k sc / (Real.sqrt 2 * ‖k‖ : ℝ) =
      phaseTime k s * annularScalar c z k := by
  have hphase : -Complex.I * (↑(s * ‖k‖) : ℂ) =
      Complex.I * (↑(-‖k‖ * s) : ℂ) := by
    push_cast
    ring
  rw [freeFlight, phaseTime, cis, annularScalar, hphase, mul_div_assoc]

private theorem plane_neg_left (k x : Space3) : plane (-k) x = conj (plane k x) := by
  simp only [plane, cis, inner_neg_left, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem inverseReal_double {f : Space3 → ℂ} (hf : Integrable f) (x : Space3) :
    inverseReal (fun k => f k + conj (f (-k))) x = 2 * inverseReal f x := by
  let F (k : Space3) := plane k x * f k
  have hp : Continuous (fun k : Space3 => plane k x) := by unfold plane cis; fun_prop
  have hF : Integrable F := hf.norm.mono' (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun k => by simp [F, plane_norm])
  have hconj : Integrable (fun k => conj (F k)) := Complex.conjCLE.integrable_comp_iff.mpr hF
  have hmate : Integrable (fun k => conj (F (-k))) :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).integrable_comp_of_integrable hconj
  have he (k : Space3) : plane k x * (f k + conj (f (-k))) = F k + conj (F (-k)) := by
    change _ = plane k x * f k + conj (plane (-k) x * f (-k))
    simp only [mul_add, map_mul, plane_neg_left, Complex.conj_conj]
  unfold inverseReal
  change _ * (∫ k, plane k x * (f k + conj (f (-k)))).re = 2 * (_ * (∫ k, F k).re)
  simp_rw [he]
  rw [integral_add hF hmate, integral_neg_eq_self (fun k => conj (F k)) volume, integral_conj,
    Complex.add_re, Complex.conj_re]
  ring

private theorem free_scalar_position (c : Constants) {z : Amp} (hz : Annular z) (s : ℝ) (x : Space3) :
    position (freeFlight s (toEnergy c z)) sc x =
      2 * inverseReal (fun k => phaseTime k s * annularScalar c z k) x := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => phaseTime k s) :=
    continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous s
  let f (k : Space3) := phaseTime k s * annularScalar c z k
  have hi : Integrable f := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [f, hb k hk, mul_zero])
  have he : (fun k => (freeFlight s (toEnergy c z) k sc +
      realMate (freeFlight s (toEnergy c z)) k sc) / (Real.sqrt 2 * ‖k‖ : ℝ)) =
      fun k => f k + conj (f (-k)) := by
    funext k
    have h := congrArg conj (freeFlight_scalar_spectrum c z s (-k))
    have hm : realMate (freeFlight s (toEnergy c z)) k sc / (Real.sqrt 2 * ‖k‖ : ℝ) =
        conj (f (-k)) := by
      simpa only [realMate, map_div₀, Complex.conj_ofReal, norm_neg, f] using h
    exact (add_div _ _ _).trans (congrArg₂ (· + ·) (freeFlight_scalar_spectrum c z s k) hm)
  exact (congrArg (fun a => inverseReal a x) he).trans (inverseReal_double hi x)

private def annularMomentum (c : Constants) (z : Amp) (k : Space3) : ℂ :=
  (-Complex.I * (‖k‖ : ℂ)) * annularScalar c z k

private theorem annularMomentum_eq (c : Constants) (z : Amp) (k : Space3) :
    annularMomentum c z k = -Complex.I * toEnergy c z k sc / Real.sqrt 2 := by
  by_cases hk : k = 0
  · subst k
    simp [annularMomentum, annularScalar, toEnergy, weightedAmp]
  · have hw : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold annularMomentum annularScalar
    push_cast
    field_simp

private theorem annular_scalar_velocity (c : Constants) {z : Amp} (hz : Annular z) (x : Space3) :
    velocity (toEnergy c z) sc x = 2 * inverseReal (annularMomentum c z) x := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => -Complex.I * (‖k‖ : ℂ)) := by fun_prop
  have hi : Integrable (annularMomentum c z) := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [annularMomentum, hb k hk, mul_zero])
  have he : (fun k => -Complex.I * (toEnergy c z k sc - realMate (toEnergy c z) k sc) /
      Real.sqrt 2) = fun k => annularMomentum c z k + conj (annularMomentum c z (-k)) := by
    funext k
    rw [annularMomentum_eq, annularMomentum_eq, map_div₀, map_mul, map_neg,
      Complex.conj_I, neg_neg, Complex.conj_ofReal, realMate]
    ring
  unfold velocity
  rw [he, inverseReal_double hi]

private theorem inverseReal_radial_integral {u : Space3 → ℂ} (hu : Integrable u) (r : ℝ) :
    r * (∫ n : Angle, inverseReal u (r • n.val) ∂solid) =
      (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, radialPlane k r * u k).re := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let K (k : Space3) (n : Angle) := plane k (r • n.val) * u k
  have hk : Continuous (fun p : Space3 × Angle => plane p.1 (r • p.2.val)) := by
    unfold plane cis
    fun_prop
  have hK : Integrable (Function.uncurry K) ((volume : Measure Space3).prod solid) := by
    apply (hu.norm.mul_prod (integrable_const (1 : ℝ) (μ := solid))).mono'
      (hk.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_fst)
    exact ae_of_all _ fun p => by simp [plane_norm]
  have hRe : (∫ n : Angle, (∫ k, K k n).re ∂solid) = (∫ n : Angle, ∫ k, K k n ∂volume ∂solid).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hK.integral_prod_right)
  have hinner (k : Space3) : (r : ℂ) * (∫ n : Angle, K k n ∂solid) = radialPlane k r * u k := by
    rw [radialPlane, sphereMoment]
    simp only [K, pow_zero, one_mul, integral_mul_const]
    ring
  simp_rw [inverseReal, ← show ∀ k x, plane k x = cis ⟪k,x⟫_ℝ from fun _ _ => rfl]
  change _ * (∫ n : Angle, _ * (∫ k, K k n).re ∂solid) = _
  rw [integral_const_mul, hRe, ← integral_integral_swap hK, ← mul_left_comm,
    ← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [hinner]

private def radialFreePosition (c : Constants) (z : Amp) (t r : ℝ) : ℝ :=
  r * ∫ n : Angle, position (freeFlight t (toEnergy c z)) sc (r • n.val) ∂solid

private def radialFreeVelocity (c : Constants) (z : Amp) (r : ℝ) : ℝ :=
  r * ∫ n : Angle, velocity (toEnergy c z) sc (r • n.val) ∂solid

private def fourierFactor : ℝ := 2 * (2 * Real.pi) ^ (-3/2 : ℝ)

private theorem radialFreePosition_eq (c : Constants) {z : Amp} (hz : Annular z) (t r : ℝ) :
    radialFreePosition c z t r =
      fourierFactor * (∫ k, (phaseTime k t * radialPlane k r) * annularScalar c z k).re := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => phaseTime k t) :=
    continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous t
  let f (k : Space3) := phaseTime k t * annularScalar c z k
  have hi : Integrable f := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [f, hb k hk, mul_zero])
  have he : (∫ n : Angle, position (freeFlight t (toEnergy c z)) sc (r • n.val) ∂solid) =
      2 * ∫ n : Angle, inverseReal f (r • n.val) ∂solid := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun n => free_scalar_position c hz t (r • n.val))
  have hk : (∫ k, radialPlane k r * f k) =
      ∫ k, (phaseTime k t * radialPlane k r) * annularScalar c z k := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => (mul_left_comm (radialPlane k r) (phaseTime k t)
      (annularScalar c z k)).trans (mul_assoc _ _ _).symm
  calc
    radialFreePosition c z t r = r * (2 * ∫ n : Angle, inverseReal f (r • n.val) ∂solid) :=
      congrArg (r * ·) he
    _ = 2 * (r * ∫ n : Angle, inverseReal f (r • n.val) ∂solid) := mul_left_comm _ _ _
    _ = fourierFactor * (∫ k, (phaseTime k t * radialPlane k r) * annularScalar c z k).re := by
      rw [inverseReal_radial_integral hi, hk, fourierFactor, mul_assoc]

private theorem radialFreeVelocity_eq (c : Constants) {z : Amp} (hz : Annular z) (r : ℝ) :
    radialFreeVelocity c z r =
      fourierFactor * (∫ k, radialPlane k r * annularMomentum c z k).re := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => -Complex.I * (‖k‖ : ℂ)) := by fun_prop
  have hi : Integrable (annularMomentum c z) := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [annularMomentum, hb k hk, mul_zero])
  have he : (∫ n : Angle, velocity (toEnergy c z) sc (r • n.val) ∂solid) =
      2 * ∫ n : Angle, inverseReal (annularMomentum c z) (r • n.val) ∂solid := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun n => annular_scalar_velocity c hz (r • n.val))
  unfold radialFreeVelocity
  rw [he, ← mul_assoc, mul_comm r (2:ℝ), mul_assoc, inverseReal_radial_integral hi,
    fourierFactor, mul_assoc]

private theorem continuous_radialPlane : Continuous (fun p : Space3 × ℝ => radialPlane p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_sphereMoment 0)

private theorem continuous_radialPlaneD : Continuous (fun p : Space3 × ℝ => radialPlaneD p.1 p.2) :=
  (continuous_sphereMoment 0).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_sphereMoment 1))

private theorem radialPlane_le (k : Space3) (r : ℝ) :
    ‖radialPlane k r‖ ≤ |r| * solid.real univ := by
  rw [radialPlane, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using sphereMoment_bound 0 k r) (abs_nonneg r)

private theorem radialPlaneD_le (k : Space3) (r : ℝ) :
    ‖radialPlaneD k r‖ ≤ (1 + |r| * ‖k‖) * solid.real univ := by
  calc
    _ ≤ ‖sphereMoment 0 k r‖ + ‖(r : ℂ) * sphereMoment 1 k r‖ := norm_add_le _ _
    _ ≤ solid.real univ + |r| * (‖k‖ * solid.real univ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (by simpa using sphereMoment_bound 0 k r)
        (mul_le_mul_of_nonneg_left (by simpa using sphereMoment_bound 1 k r) (abs_nonneg r))
    _ = _ := by ring

private def affineRadialKernel (s a r b : ℝ) (t : ℝ) (k : Space3) : ℂ :=
  phaseTime k (s + a * t) * radialPlane k (r + b * t)

private def affineRadialKernelD (s a r b : ℝ) (t : ℝ) (k : Space3) : ℂ :=
  phaseTime k (s + a * t) *
    ((b : ℂ) * radialPlaneD k (r + b * t) -
      Complex.I * (‖k‖ : ℂ) * (a : ℂ) * radialPlane k (r + b * t))

private theorem affineRadialKernel_hasDeriv (s a r b : ℝ) (t : ℝ) (k : Space3) :
    HasDerivAt (fun u => affineRadialKernel s a r b u k) (affineRadialKernelD s a r b t k) t := by
  have hAffine (d e : ℝ) : HasDerivAt (fun u => d + e * u) e t :=
    ((hasDerivAt_id' t).const_mul e).const_add d |>.congr_deriv (mul_one _)
  have h := ((QG.Scalar.Barriers.hasDerivAt_cis (-‖k‖) (s + a * t)).scomp t
      (hAffine s a)).mul ((radialPlane_hasDeriv k (r + b * t)).scomp t (hAffine r b))
  change HasDerivAt (fun u => affineRadialKernel s a r b u k) _ t at h
  apply h.congr_deriv
  simp only [affineRadialKernelD, phaseTime, Function.comp_apply, Complex.ofReal_neg,
    Complex.real_smul]
  ring

private theorem affineRadialKernelD_le (s a r b u R : ℝ) (k : Space3)
    (hR : |r + b * u| ≤ R) :
    ‖affineRadialKernelD s a r b u k‖ ≤
      (|b| * (1 + R * ‖k‖) + ‖k‖ * |a| * R) * solid.real univ := by
  simp only [affineRadialKernelD, norm_mul, phaseTime_norm, one_mul]
  calc
    _ ≤ ‖(b : ℂ) * radialPlaneD k (r + b * u)‖ +
        ‖Complex.I * (‖k‖ : ℂ) * (a : ℂ) * radialPlane k (r + b * u)‖ := norm_sub_le _ _
    _ ≤ |b| * ((1 + R * ‖k‖) * solid.real univ) +
        ‖k‖ * |a| * (R * solid.real univ) := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg k)]
      gcongr
      · exact (radialPlaneD_le _ _).trans (by gcongr)
      · exact (radialPlane_le _ _).trans (by gcongr)
    _ = _ := by ring

private theorem radialFreePosition_affine_deriv (c : Constants) {z : Amp} (hz : Annular z)
    (s a r b t : ℝ) :
    HasDerivAt (fun u => radialFreePosition c z (s + a * u) (r + b * u))
      (fourierFactor * (∫ k, affineRadialKernelD s a r b t k * annularScalar c z k).re) t := by
  obtain ⟨hc, B, _, hB⟩ := annularScalar_cutoff c hz
  let R := |r + b * t| + |b|
  let F (u : ℝ) (k : Space3) := affineRadialKernel s a r b u k * annularScalar c z k
  let D (u : ℝ) (k : Space3) := affineRadialKernelD s a r b u k * annularScalar c z k
  let C (k : Space3) := (|b| * (1 + R * ‖k‖) + ‖k‖ * |a| * R) * solid.real univ *
    ‖annularScalar c z k‖
  have hp (u : ℝ) : Continuous (fun k : Space3 => phaseTime k (s + a * u)) :=
    continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous (s + a * u)
  have hRadial (u : ℝ) : Continuous (fun k : Space3 => radialPlane k (r + b * u)) :=
    continuous_spatial_slice (F := fun p => radialPlane p.1 p.2) continuous_radialPlane (r + b * u)
  have hF (u : ℝ) : Continuous (F u) := by
    unfold F affineRadialKernel
    exact ((hp u).mul (hRadial u)).mul hc
  have hD (u : ℝ) : Continuous (D u) := by
    unfold D affineRadialKernelD
    have h₁ : Continuous (fun k : Space3 => radialPlaneD k (r + b * u)) :=
      continuous_spatial_slice (F := fun p => radialPlaneD p.1 p.2) continuous_radialPlaneD (r + b * u)
    exact ((hp u).mul
      ((continuous_const.mul h₁).sub ((by fun_prop : Continuous
        (fun k : Space3 => Complex.I * (‖k‖ : ℂ) * (a : ℂ))).mul (hRadial u)))).mul hc
  have hC : Integrable C := by
    have h : Continuous C := by unfold C; fun_prop
    exact h.integrable_of_hasCompactSupport <| HasCompactSupport.intro
      (isCompact_closedBall (0 : Space3) B) fun k hk => by
        have hk' : B < ‖k‖ := by simpa using hk
        simp [C, hB k hk']
  have hbound : ∀ᵐ k ∂(volume : Measure Space3), ∀ u ∈ Metric.ball t 1, ‖D u k‖ ≤ C k :=
    ae_of_all _ fun k u hu => by
      have he : |u - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hR : |r + b * u| ≤ R := by
        rw [show r + b * u = (r + b * t) + b * (u - t) by ring]
        have hb' : |b * (u - t)| ≤ |b| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg b) he.le
        exact (abs_add_le _ _).trans (add_le_add (le_refl _) hb')
      simpa only [D, C, norm_mul] using
        mul_le_mul_of_nonneg_right (affineRadialKernelD_le s a r b u R k hR) (norm_nonneg _)
  have hi : Integrable (F t) := integrable_of_support_ball (b := B) (hF t)
    (fun k hk => by simp only [F, hB k hk, mul_zero])
  have hd : HasDerivAt (fun u => ∫ k, F u k) (∫ k, D t k) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := D) (bound := C) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable) hi
      (hD t).aestronglyMeasurable hbound hC
      (ae_of_all _ fun k u _ => (affineRadialKernel_hasDeriv s a r b u k).mul_const
        (annularScalar c z k))).2
  have he : (fun u => radialFreePosition c z (s + a * u) (r + b * u)) =
      fun u => fourierFactor * (∫ k, F u k).re :=
    funext fun u => radialFreePosition_eq c hz (s + a * u) (r + b * u)
  rw [he]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul fourierFactor

private def radialFreePositionD (c : Constants) (z : Amp) (r : ℝ) : ℝ :=
  fourierFactor * (∫ k, radialPlaneD k r * annularScalar c z k).re

private theorem radialFreePosition_mark_deriv (c : Constants) {z : Amp} (hz : Annular z) (r : ℝ) :
    HasDerivAt (radialFreePosition c z 0) (radialFreePositionD c z r) r := by
  simpa [affineRadialKernelD, phaseTime, cis, radialFreePositionD] using
    radialFreePosition_affine_deriv c hz 0 0 0 1 r

private theorem radialFreePosition_cone_deriv (c : Constants) {z : Amp} (hz : Annular z)
    (T r : ℝ) :
    HasDerivAt (fun t => radialFreePosition c z (T-t) t)
      (radialFreePositionD c z (2*r-T) - radialFreeVelocity c z (2*r-T)) r := by
  have h := radialFreePosition_affine_deriv c hz T (-1) 0 1 r
  have hpath : (fun t => radialFreePosition c z (T-t) t) =
      (fun t => radialFreePosition c z (T + (-1)*t) (0 + 1*t)) := by
    funext t
    simp [sub_eq_add_neg]
  rw [hpath]
  refine h.congr_deriv ?_
  rw [radialFreePositionD, radialFreeVelocity_eq c hz]
  have he (k : Space3) : affineRadialKernelD T (-1) 0 1 r k =
      radialCharacteristic k (2*r-T) := by
    have hh := (affineRadialKernel_hasDeriv T (-1) 0 1 r k).deriv
    rw [← hh]
    have hcurve : (fun u => affineRadialKernel T (-1) 0 1 u k) =
        fun u => cis (-‖k‖ * (T-u)) * radialPlane k u := by
      funext u
      simp [affineRadialKernel, phaseTime, sub_eq_add_neg]
    rw [hcurve, (radialPlane_cone_deriv k T r).deriv]
  have hTransport : (∫ k, affineRadialKernelD T (-1) 0 1 r k * annularScalar c z k) =
      ∫ k, radialCharacteristic k (2*r-T) * annularScalar c z k :=
    integral_congr_ae (ae_of_all _ fun k => congrArg (· * annularScalar c z k) (he k))
  have hp : Continuous (fun k : Space3 => radialPlaneD k (2 * r - T)) :=
    continuous_spatial_slice (F := fun p => radialPlaneD p.1 p.2) continuous_radialPlaneD (2 * r - T)
  have hv : Continuous (fun k : Space3 => radialPlane k (2 * r - T) * (-Complex.I * (‖k‖ : ℂ))) :=
    (continuous_spatial_slice (F := fun p => radialPlane p.1 p.2) continuous_radialPlane (2 * r - T)).mul
      (by fun_prop : Continuous (fun k : Space3 => -Complex.I * (‖k‖ : ℂ)))
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hi : Integrable (fun k => radialPlaneD k (2 * r - T) * annularScalar c z k) :=
    integrable_of_support_ball (b := b) (hp.mul hc)
      (fun k hk => by simp only [hb k hk, mul_zero])
  have hj : Integrable (fun k => (radialPlane k (2 * r - T) * (-Complex.I * (‖k‖ : ℂ))) *
      annularScalar c z k) :=
    integrable_of_support_ball (b := b) (hv.mul hc)
      (fun k hk => by simp only [hb k hk, mul_zero])
  have hj' : Integrable (fun k => radialPlane k (2 * r - T) * annularMomentum c z k) :=
    hj.congr (ae_of_all _ fun k => mul_assoc _ _ _)
  have hd (k : Space3) : radialCharacteristic k (2*r-T) * annularScalar c z k =
      radialPlaneD k (2*r-T) * annularScalar c z k -
        radialPlane k (2*r-T) * ((-Complex.I * (‖k‖ : ℂ)) * annularScalar c z k) := by
    unfold radialCharacteristic
    ring
  have hInt : (∫ k, radialCharacteristic k (2*r-T) * annularScalar c z k) =
      (∫ k, radialPlaneD k (2*r-T) * annularScalar c z k) -
        ∫ k, radialPlane k (2*r-T) * annularMomentum c z k := by
    rw [← integral_sub hi hj']
    exact integral_congr_ae (ae_of_all _ hd)
  rw [hTransport, hInt, Complex.sub_re, mul_sub]

private theorem continuous_integral_annular {F : ℝ × Space3 → ℂ} (hF : Continuous F)
    {b : ℝ} (hz : ∀ t k, b < ‖k‖ → F (t,k) = 0) :
    Continuous (fun t => ∫ k, F (t,k)) := by
  have he (t : ℝ) : (∫ k in Metric.closedBall (0 : Space3) b, F (t,k)) = ∫ k, F (t,k) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk => hz t k (by simpa using hk)
  simp_rw [← he]
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun t k => F (t,k)) hF (isCompact_closedBall _ _)

private theorem radialFreePositionD_continuous (c : Constants) {z : Amp} (hz : Annular z) :
    Continuous (radialFreePositionD c z) := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hD : Continuous (fun p : ℝ × Space3 =>
      radialPlaneD p.2 p.1 * annularScalar c z p.2) :=
    (continuous_radialPlaneD.comp (continuous_snd.prodMk continuous_fst)).mul (hc.comp continuous_snd)
  exact continuous_const.mul (Complex.continuous_re.comp
    (continuous_integral_annular (b := b) hD fun t k hk => by simp [hb k hk]))

private theorem radialFreeVelocity_continuous (c : Constants) {z : Amp} (hz : Annular z) :
    Continuous (radialFreeVelocity c z) := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hD : Continuous (fun p : ℝ × Space3 =>
      radialPlane p.2 p.1 * annularMomentum c z p.2) := by
    unfold annularMomentum
    exact (continuous_radialPlane.comp (continuous_snd.prodMk continuous_fst)).mul
      ((by fun_prop : Continuous (fun p : ℝ × Space3 => -Complex.I * (‖p.2‖ : ℂ))).mul
        (hc.comp continuous_snd))
  rw [show radialFreeVelocity c z = _ from funext (radialFreeVelocity_eq c hz)]
  exact continuous_const.mul (Complex.continuous_re.comp
    (continuous_integral_annular (b := b) hD fun t k hk => by simp [annularMomentum, hb k hk]))

private theorem ae_complex_eq_everywhere {f g : Space3 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[volume] g) : f = g := by
  ext x : 1
  exact Measure.eqOn_open_of_ae_eq (by simpa only [Measure.restrict_univ] using he)
    isOpen_univ hf.continuousOn hg.continuousOn (mem_univ x)

private theorem annular_screen_everywhere {z : Amp} (hz : Annular z) (k : Space3) : Screen k (z k) := by
  have hc (i : Component) : Continuous (fun k => z k i) := (hz.2.1 i 0).continuous
  refine ⟨fun i j => congrFun (ae_complex_eq_everywhere (hc _) (hc _)
    (hz.1.2.mono fun k hk => hk.1 i j)) k, ?_, fun j => ?_⟩
  · exact congrFun (ae_complex_eq_everywhere (continuous_finsetSum _ fun i _ => hc _)
      continuous_const (hz.1.2.mono fun _ h => h.2.1)) k
  · have hcoordinate (i : Axis) : Continuous (fun k : Space3 => (k i : ℂ)) := by fun_prop
    exact congrFun (ae_complex_eq_everywhere (continuous_finsetSum _ fun i _ => (hcoordinate i).mul (hc _))
      continuous_const (hz.1.2.mono fun _ h => h.2.2 j)) k

private theorem mark_pair_radial_label (c : Constants) {A : ℝ} {g dg : ℝ → ℝ}
    (W : Label) (h0q : W.1.1 = 0) (h0p : W.2.1 = 0)
    (hU : ∀ x : Space3, x ≠ 0 → W.1.2 x = A * (g ‖x‖ / ‖x‖))
    (hV : ∀ x : Space3, x ≠ 0 → W.2.2 x = (-A/2) * (dg ‖x‖ / ‖x‖))
    {z : Amp} (hz : Annular z) :
    2 * c.hbar * (pairAmp z (amplitude c.hbar W)).im =
      A * ∫ r in Ioi (0 : ℝ),
        -(radialFreePosition c z 0 r * (dg r / 2)) - radialFreeVelocity c z r * g r := by
  obtain ⟨Z, hZ⟩ := Fields.annularAmplitude_exists_label c.quantum hz (annular_screen_everywhere hz)
  have hPair : 2 * c.hbar * (pairAmp z (amplitude c.hbar W)).im = sigma Z W := by
    rw [← hZ, ← Boson.amplitude_sigma c.quantum]
  let q : Function3 := Z.1.2
  let p : Function3 := Z.2.2
  let u : Function3 := W.1.2
  let v : Function3 := W.2.2
  have hq : position (toEnergy c z) sc = q := by
    rw [← hZ]
    exact (Canonical.CarrierLabels.readLabel c Z sc).1
  have hp : velocity (toEnergy c z) sc = p := by
    rw [← hZ]
    exact (Canonical.CarrierLabels.readLabel c Z sc).2
  have hqv : Integrable (fun x => q x * v x) :=
    (Z.1.2.memLp 2 volume).integrable_mul (W.2.2.memLp 2 volume)
  have hpu : Integrable (fun x => p x * u x) :=
    (Z.2.2.memLp 2 volume).integrable_mul (W.1.2.memLp 2 volume)
  have hflat : sigma Z W = ∫ x, q x * v x - p x * u x := by
    rw [sigma, flat, flat, h0q, h0p]
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (integral_sub hqv hpu).symm
  have hi : Integrable (fun x => q x * v x - p x * u x) := hqv.sub hpu
  rw [hPair, hflat, polar_integral hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  let : IsFiniteMeasure QG.Geometry.angular := by unfold QG.Geometry.angular; infer_instance
  have hpos : 0 < r := hr
  have hAng (n : Angle) : ‖r • n.val‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hpos.le, mul_one]
  have hqC : Continuous (fun n : Angle => q (r • n.val)) := by exact Z.1.2.continuous.comp (by fun_prop)
  have hpC : Continuous (fun n : Angle => p (r • n.val)) := by exact Z.2.2.continuous.comp (by fun_prop)
  have hqI : Integrable (fun n : Angle => q (r • n.val)) QG.Geometry.angular :=
    hqC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpI : Integrable (fun n : Angle => p (r • n.val)) QG.Geometry.angular :=
    hpC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G := g r
  let D := dg r
  have he (n : Angle) : q (r • n.val) * v (r • n.val) - p (r • n.val) * u (r • n.val) =
      (-(A * D)/(2 * r)) * q (r • n.val) - (A * G / r) * p (r • n.val) := by
    have hn : r • n.val ≠ 0 := norm_ne_zero_iff.mp (((hAng n).trans_ne hpos.ne'))
    change q (r • n.val) * W.2.2 (r • n.val) - p (r • n.val) * W.1.2 (r • n.val) = _
    rw [hU _ hn, hV _ hn, hAng]
    dsimp only [G, D]
    field_simp [hpos.ne']
  have htime : freeFlight 0 (toEnergy c z) = toEnergy c z := by
    funext k i
    simp [freeFlight]
  have hq0 : position (freeFlight 0 (toEnergy c z)) sc = q := by
    rw [htime]
    exact hq
  dsimp only
  simp_rw [he]
  rw [integral_sub (hqI.const_mul _) (hpI.const_mul _), integral_const_mul, integral_const_mul,
    radialFreePosition, radialFreeVelocity, hq0, hp]
  change r ^ 2 * (-(A * D)/(2 * r) * (∫ n : Angle, q (r • n.val) ∂QG.Geometry.angular) -
      (A * G/r) * (∫ n : Angle, p (r • n.val) ∂QG.Geometry.angular)) =
    A * (-(r * (∫ n : Angle, q (r • n.val) ∂QG.Geometry.angular) * (D/2)) -
      r * (∫ n : Angle, p (r • n.val) ∂QG.Geometry.angular) * G)
  field_simp [hpos.ne']

private theorem mark_pair_radial (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo I.center I.B) {z : Amp} (hz : Annular z) :
    2 * c.hbar * (pairAmp z (amplitude c.hbar (scalarMonopoleLabel H I hg hs))).im =
      (H.atMode scalarMonopoleMode 0) *
        ∫ r in Ioi (0 : ℝ),
          -(radialFreePosition c z 0 r * (deriv g (I.center + r / 2) / 2)) -
            radialFreeVelocity c z r * g (I.center + r / 2) := by
  let W := scalarMonopoleLabel H I hg hs
  have hW := (scalarMonopoleLabel_data c H I hg hs).2.2.1
  apply mark_pair_radial_label c W rfl rfl _ _ hz
  · intro x _
    exact (congrFun (Canonical.CarrierLabels.readLabel c W sc).1 x).symm.trans (hW x).1
  · intro x _
    exact (congrFun (Canonical.CarrierLabels.readLabel c W sc).2 x).symm.trans (hW x).2

private theorem cauchy_radial_integral (c : Constants) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo I.center I.B) {z : Amp} (hz : Annular z) :
    (∫ r in Ioi (0 : ℝ), -(radialFreePosition c z 0 r * (deriv g (I.center + r / 2) / 2)) -
        radialFreeVelocity c z r * g (I.center + r / 2)) =
      2 * ∫ t in I.center..(2 * I.center),
        (radialFreePositionD c z (2*t - 2*I.center) -
          radialFreeVelocity c z (2*t - 2*I.center)) * g t := by
  let T := 2 * I.center
  let Q := radialFreePosition c z 0
  let D := radialFreePositionD c z
  let P := radialFreeVelocity c z
  let G (r : ℝ) := g (I.center + r/2)
  let G' (r : ℝ) := deriv g (I.center + r/2) / 2
  have hC : 0 < I.center := I.inside.1.trans I.inside.2
  have hT : 0 < T := by dsimp [T]; positivity
  have hBT : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hZero {t : ℝ} (ht : t ∉ Ioo I.center I.B) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hs h)
  have h'Zero {t : ℝ} (ht : t ∉ Ioo I.center I.B) : deriv g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hs (tsupport_deriv_subset h))
  have hQ : ∀ r, HasDerivAt Q (D r) r := radialFreePosition_mark_deriv c hz
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun r => (hQ r).continuousAt
  have hDc : Continuous D := radialFreePositionD_continuous c hz
  have hPc : Continuous P := radialFreeVelocity_continuous c hz
  have hG : ∀ r, HasDerivAt G (G' r) r := by
    intro r
    have h := ((hg.differentiable (by simp) (I.center+r/2)).hasDerivAt.comp r
      (((hasDerivAt_id' r).div_const 2).const_add I.center))
    simpa only [G, G', div_eq_mul_inv, Function.comp_def, one_mul] using h
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt
  have hG'c : Continuous G' := (hg.continuous_deriv (by simp)).comp
    (by fun_prop : Continuous (fun r : ℝ => I.center + r/2)) |>.div_const 2
  have hG0 : G 0 = 0 := by simp [G, hZero (show I.center ∉ Ioo I.center I.B by simp)]
  have hGT : G T = 0 := hZero fun ht => hBT.not_ge (by dsimp [T] at ht ⊢; linarith [ht.2])
  have hcut : (∫ r in Ioi (0 : ℝ), -(Q r * G' r) - P r * G r) =
      ∫ r in 0..T, -(Q r * G' r) - P r * G r := by
    rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ h => h.1)
    intro r hr
    have hrT : T < r := not_le.mp fun h => hr.2 ⟨hr.1, h⟩
    have harg : I.center + r/2 ∉ Ioo I.center I.B := fun h => by
      dsimp [T] at hBT hrT
      linarith [h.2]
    simp [G, G', hZero harg, h'Zero harg]
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hQc.continuousOn hGc.continuousOn (fun r _ => hQ r) (fun r _ => hG r)
    (hDc.intervalIntegrable 0 T) (hG'c.intervalIntegrable 0 T)
  simp only [hGT, hG0, mul_zero, sub_self, zero_sub] at hIBP
  have hQG : IntervalIntegrable (fun r => -(Q r * G' r)) volume 0 T :=
    ((hQc.mul hG'c).neg).intervalIntegrable 0 T
  have hPG : IntervalIntegrable (fun r => P r * G r) volume 0 T :=
    (hPc.mul hGc).intervalIntegrable 0 T
  have hDG : IntervalIntegrable (fun r => D r * G r) volume 0 T :=
    (hDc.mul hGc).intervalIntegrable 0 T
  rw [hcut, intervalIntegral.integral_sub hQG hPG, intervalIntegral.integral_neg, hIBP,
    neg_neg, ← intervalIntegral.integral_sub hDG hPG]
  let f (t : ℝ) := (D (2*t-T) - P (2*t-T)) * g t
  have he' : (∫ r in 0..T, (D r * G r - P r * G r)) = ∫ r in 0..T, f ((1/2)*r+I.center) := by
    apply intervalIntegral.integral_congr
    intro r _
    have hr : 2 * ((1/2)*r+I.center) - T = r := by unfold T; ring
    dsimp only [f, G]
    rw [hr, show (1/2)*r+I.center = I.center+r/2 by ring, sub_mul]
  rw [he', intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2 : ℝ) ≠ 0) I.center]
  have hx : (1 / 2 : ℝ) * T + I.center = T := by unfold T; ring
  norm_num [hx, smul_eq_mul]
  rfl

private theorem radialFreePosition_odd (c : Constants) {z : Amp} (hz : Annular z) (t : ℝ) :
    Function.Odd (radialFreePosition c z t) := by
  intro r
  rw [radialFreePosition_eq c hz, radialFreePosition_eq c hz]
  simp_rw [radialPlane_odd _ r, mul_neg, neg_mul, integral_neg, Complex.neg_re]
  rw [mul_neg]

private theorem radialFreeVelocity_odd (c : Constants) {z : Amp} (hz : Annular z) :
    Function.Odd (radialFreeVelocity c z) := by
  intro r
  rw [radialFreeVelocity_eq c hz, radialFreeVelocity_eq c hz]
  simp_rw [radialPlane_odd _ r, neg_mul, integral_neg, Complex.neg_re, mul_neg]

private theorem cauchy_radial_integral_fullBand (c : Constants) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) {z : Amp} (hz : Annular z) :
    (∫ r in Ioi (0 : ℝ), -(radialFreePosition c z 0 r *
        ((deriv g (I.center + r/2) - deriv g (I.center - r/2)) / 2)) -
      radialFreeVelocity c z r * (g (I.center + r/2) - g (I.center - r/2))) =
      2 * ∫ t in 0..(2 * I.center),
        (radialFreePositionD c z (2*t - 2*I.center) -
          radialFreeVelocity c z (2*t - 2*I.center)) * g t := by
  let T := 2 * I.center
  let Q := radialFreePosition c z 0
  let D := radialFreePositionD c z
  let P := radialFreeVelocity c z
  let G (r : ℝ) := g (I.center + r/2)
  let G' (r : ℝ) := deriv g (I.center + r/2) / 2
  let F (r : ℝ) := -(Q r * G' r) - P r * G r
  have hC : 0 < I.center := I.inside.1.trans I.inside.2
  have hT : 0 < T := by dsimp [T]; positivity
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hzero (f : ℝ → ℝ) (hf : tsupport f ⊆ I.range) (r : ℝ) (hr : T ≤ r) :
      f (I.center + r/2) = 0 ∧ f (I.center - r/2) = 0 := by
    constructor <;> apply image_eq_zero_of_notMem_tsupport
    · intro h
      have hh := (hf h).2
      dsimp [T] at hr hB
      linarith
    · intro h
      have hh := (hf h).1
      dsimp [T] at hr
      linarith
  have hQ : ∀ r, HasDerivAt Q (D r) r := radialFreePosition_mark_deriv c hz
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun r => (hQ r).continuousAt
  have hDc : Continuous D := radialFreePositionD_continuous c hz
  have hPc : Continuous P := radialFreeVelocity_continuous c hz
  have hG (r : ℝ) : HasDerivAt G (G' r) r := by
    have h := ((hg.differentiable (by simp) (I.center+r/2)).hasDerivAt.comp r
      (((hasDerivAt_id' r).div_const 2).const_add I.center))
    simpa only [G, G', div_eq_mul_inv, Function.comp_def, one_mul] using h
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG r).continuousAt
  have hG'c : Continuous G' := (hg.continuous_deriv (by simp)).comp
    (by fun_prop : Continuous (fun r : ℝ => I.center + r/2)) |>.div_const 2
  have hFc : Continuous F := (hQc.mul hG'c).neg.sub (hPc.mul hGc)
  have hcut : (∫ r in Ioi (0 : ℝ), -(Q r *
        ((deriv g (I.center + r/2) - deriv g (I.center - r/2)) / 2)) -
      P r * (g (I.center + r/2) - g (I.center - r/2))) =
        ∫ r in 0..T, F r + F (-r) := by
    rw [intervalIntegral.integral_of_le hT.le]
    have hsub : Ioc (0 : ℝ) T ⊆ Ioi 0 := fun _ h => h.1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
      (fun r hr => by
        have hrT : T ≤ r := (not_le.mp fun h => hr.2 ⟨hr.1, h⟩).le
        obtain ⟨hp, hm⟩ := hzero g hs r hrT
        obtain ⟨hp', hm'⟩ := hzero (deriv g) (tsupport_deriv_subset.trans hs) r hrT
        simp [hp, hm, hp', hm'])]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only [F, G, G']
    rw [show Q (-r) = -Q r from radialFreePosition_odd c hz 0 r,
      show P (-r) = -P r from radialFreeVelocity_odd c hz r,
      neg_div, ← sub_eq_add_neg]
    ring
  have hjoin : (∫ r in 0..T, F r + F (-r)) = ∫ r in (-T)..T, F r := by
    have hcomp : Continuous (fun r => F (-r)) := hFc.comp continuous_neg
    rw [intervalIntegral.integral_add (hFc.intervalIntegrable 0 T)
      (hcomp.intervalIntegrable 0 T), intervalIntegral.integral_comp_neg, neg_zero,
      add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hFc.intervalIntegrable (-T) 0) (hFc.intervalIntegrable 0 T)]
  have hGT : G T = 0 := (hzero g hs T le_rfl).1
  have hGnT : G (-T) = 0 := by
    simpa only [G, neg_div, ← sub_eq_add_neg] using (hzero g hs T le_rfl).2
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hQc.continuousOn hGc.continuousOn (fun r _ => hQ r) (fun r _ => hG r)
    (hDc.intervalIntegrable (-T) T) (hG'c.intervalIntegrable (-T) T)
  simp only [hGT, hGnT, mul_zero, sub_self, zero_sub] at hIBP
  have hQG : IntervalIntegrable (fun r => -(Q r * G' r)) volume (-T) T :=
    ((hQc.mul hG'c).neg).intervalIntegrable (-T) T
  have hPG : IntervalIntegrable (fun r => P r * G r) volume (-T) T :=
    (hPc.mul hGc).intervalIntegrable (-T) T
  have hDG : IntervalIntegrable (fun r => D r * G r) volume (-T) T :=
    (hDc.mul hGc).intervalIntegrable (-T) T
  change (∫ r in Ioi (0 : ℝ), -(Q r *
        ((deriv g (I.center + r/2) - deriv g (I.center - r/2)) / 2)) -
      P r * (g (I.center + r/2) - g (I.center - r/2))) = _
  rw [hcut, hjoin, show F = _ from rfl, intervalIntegral.integral_sub hQG hPG,
    intervalIntegral.integral_neg, hIBP, neg_neg, ← intervalIntegral.integral_sub hDG hPG]
  let f (t : ℝ) := (D (2*t-T) - P (2*t-T)) * g t
  have he : (∫ r in (-T)..T, (D r * G r - P r * G r)) =
      ∫ r in (-T)..T, f ((1/2)*r+I.center) := by
    apply intervalIntegral.integral_congr
    intro r _
    have hr : 2 * ((1/2)*r+I.center) - T = r := by unfold T; ring
    dsimp only [f, G]
    rw [hr, show (1/2)*r+I.center = I.center+r/2 by ring, sub_mul]
  rw [he, intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2 : ℝ) ≠ 0) I.center]
  have hx : (1 / 2 : ℝ) * T + I.center = T := by unfold T; ring
  have hy : -((1 / 2 : ℝ) * T) + I.center = 0 := by unfold T; ring
  norm_num [hx, hy, smul_eq_mul]
  rfl

private theorem flatScalarTrace_eq_radial (c : Constants) (H : Harmonics) (I : Band)
    (z : Amp) (t : ℝ) : flatScalarTrace c H I z t =
      H.atMode scalarMonopoleMode 0 * radialFreePosition c z (2*I.center-t) t := by
  unfold flatScalarTrace readScalar radialFreePosition
  simp_rw [degreeZero_harmonic_eq H, integral_mul_const]
  ring

private theorem scalar_cone_flux_radial (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Ioo I.center I.B) {z : Amp} (hz : Annular z) :
    (∫ t in Ioi (0 : ℝ), deriv (flatScalarTrace c H I z) t * g t) =
      H.atMode scalarMonopoleMode 0 * ∫ t in I.center..(2*I.center),
        (radialFreePositionD c z (2*t - 2*I.center) -
          radialFreeVelocity c z (2*t - 2*I.center)) * g t := by
  have hC : 0 < I.center := I.inside.1.trans I.inside.2
  have hT : I.center < 2*I.center := by linarith
  have hBT : I.B < 2*I.center := by unfold Band.B; linarith [I.inside.2]
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hsub : Ioo I.center (2*I.center) ⊆ Ioi 0 := fun _ h => hC.trans h.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    (fun t ht => by
      have hg : g t = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ht.2 ⟨(hs h).1, (hs h).2.trans hBT⟩)
      simp [hg])]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [show flatScalarTrace c H I z = _ from funext (flatScalarTrace_eq_radial c H I z)]
  have hd := (radialFreePosition_cone_deriv c hz (2*I.center) t).const_mul (H.atMode scalarMonopoleMode 0)
  change deriv (fun s => H.atMode scalarMonopoleMode 0 *
    radialFreePosition c z (2*I.center-s) s) t * g t = _
  rw [hd.deriv, mul_assoc]

private theorem scalar_cone_flux_radial_fullBand (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hs : tsupport g ⊆ I.range) {z : Amp} (hz : Annular z) :
    (∫ t in Ioi (0 : ℝ), deriv (flatScalarTrace c H I z) t * g t) =
      H.atMode scalarMonopoleMode 0 * ∫ t in 0..(2*I.center),
        (radialFreePositionD c z (2*t - 2*I.center) -
          radialFreeVelocity c z (2*t - 2*I.center)) * g t := by
  have hC : 0 < I.center := I.inside.1.trans I.inside.2
  have hT : 0 ≤ 2*I.center := by linarith
  have hBT : I.B < 2*I.center := by unfold Band.B; linarith [I.inside.2]
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hsub : Ioo 0 (2*I.center) ⊆ Ioi 0 := fun _ h => h.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    (fun t ht => by
      have hg : g t = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => ht.2 ⟨ht.1, (hs h).2.trans hBT⟩)
      simp [hg])]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  rw [show flatScalarTrace c H I z = _ from funext (flatScalarTrace_eq_radial c H I z)]
  have hd := (radialFreePosition_cone_deriv c hz (2*I.center) t).const_mul
    (H.atMode scalarMonopoleMode 0)
  change deriv (fun s => H.atMode scalarMonopoleMode 0 *
    radialFreePosition c z (2*I.center-s) s) t * g t = _
  rw [hd.deriv, mul_assoc]

/-- The compact scalar monopole for the whole open band induces the physical
flux on the full positive ray at the same Cauchy mark. -/
theorem scalarMonopoleFullBand_flux (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    ScalarMonopoleFlux c H I g (amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs)) := by
  intro z hz
  let W := scalarMonopoleFullBandLabel H I hg hs
  let G (r : ℝ) := g (I.center + r/2) - g (I.center - r/2)
  let D (r : ℝ) := deriv g (I.center + r/2) - deriv g (I.center - r/2)
  let A := H.atMode scalarMonopoleMode 0
  have hW := (scalarMonopoleFullBandLabel_data c H I hg hs).2.2
  have hU (p : Space3) (hp : p ≠ 0) : W.1.2 p = A * (G ‖p‖ / ‖p‖) :=
    (congrFun (Canonical.CarrierLabels.readLabel c W sc).1 p).symm.trans (hW p hp).1
  have hV (p : Space3) (hp : p ≠ 0) : W.2.2 p = (-A/2) * (D ‖p‖ / ‖p‖) :=
    (congrFun (Canonical.CarrierLabels.readLabel c W sc).2 p).symm.trans (hW p hp).2
  have h := mark_pair_radial_label c W rfl rfl hU hV hz
  dsimp only [G, D] at h
  rw [cauchy_radial_integral_fullBand c I hg hs hz] at h
  rw [scalar_cone_flux_radial_fullBand c H I hs hz]
  dsimp [W, A] at h
  linarith

/-- The marked scalar monopole supplies the integrability and flux identity
of the modal duality clause on any matched annular ray family. -/
theorem scalarMonopoleFullBand_modeFlux (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) :
    let integrand := fun t => deriv (Canonical.FlatCone.profile c H z U scalarMonopoleMode) t * g t
    IntegrableOn integrand (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), integrand t) =
        c.hbar * (pairAmp z (amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs))).im := by
  let D (t : ℝ) := H.atMode scalarMonopoleMode 0 *
    (radialFreePositionD c z (2*t - 2*I.center) -
      radialFreeVelocity c z (2*t - 2*I.center))
  have hD (t : ℝ) : deriv (flatScalarTrace c H I z) t = D t := by
    rw [show flatScalarTrace c H I z = _ from funext (flatScalarTrace_eq_radial c H I z)]
    exact ((radialFreePosition_cone_deriv c hz (2*I.center) t).const_mul _).deriv
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      deriv (Canonical.FlatCone.profile c H z U scalarMonopoleMode) t =
        deriv (flatScalarTrace c H I z) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact flatScalarTrace_eq_profile hz hU hs
  have ha : Continuous (fun t : ℝ => 2*t - 2*I.center) := by fun_prop
  have hc : Continuous D := continuous_const.mul
    (((radialFreePositionD_continuous c hz).comp ha).sub
      ((radialFreeVelocity_continuous c hz).comp ha))
  have hgK : HasCompactSupport g := IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g)
    (hs.trans Ioo_subset_Icc_self)
  have hi : Integrable (fun t => D t * g t) :=
    (hc.mul hg.continuous).integrable_of_hasCompactSupport (hgK.mul_left (f := D))
  constructor
  · exact hi.integrableOn.congr_fun (fun t ht => by rw [he t ht, hD t]) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [he t ht])]
    exact scalarMonopoleFullBand_flux c H I hg hs z hz

/-- Every smooth scalar monopole supported in the open band has the explicit
smooth-energy Cauchy representative whenever a certified inverse is supplied. -/
theorem scalarMonopoleFullBand_admitted {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range)
    (hY : smoothList (scalarMonopole g) I.range) :
    B.test (scalarMonopole g) =ᵐ[volume]
      amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs) ∧
      B.Admitted (scalarMonopole g) := by
  let f := amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs)
  have hData := scalarMonopoleFullBandLabel_data c H I hg hs
  have hFlux := scalarMonopoleFullBand_flux c H I hg hs
  have hEq : B.test (scalarMonopole g) =ᵐ[volume] f := by
    apply amplitude_eq_of_annular_im (B.finite _ hY).1 hData.1
    intro z hz
    exact mul_left_cancel₀ c.quantum.ne'
      ((scalarMonopoleFlux_inverse B hY z hz).symm.trans (hFlux z hz))
  refine ⟨hEq, hY, fun m => ?_⟩
  have hm : xWeight m (toEnergy c (B.test (scalarMonopole g))) =ᵐ[volume]
      xWeight m (toEnergy c f) :=
    hEq.mono fun k hk => by simp only [xWeight, toEnergy, weightedAmp, hk]
  exact ⟨fun i => (hData.2.1 m).1 i |>.ae_eq (hm.fun_comp fun v => v i).symm,
    ((hData.2.1 m).2.and hm).mono fun k ⟨hsk, hk⟩ => hk ▸ hsk⟩

/-- The explicit compact Schwartz monopole has the scalar full-ray flux
against every annular free amplitude at the physical mark. -/
theorem scalarMonopole_flux (c : Constants) (H : Harmonics) (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo I.center I.B) :
    ScalarMonopoleFlux c H I g (amplitude c.hbar (scalarMonopoleLabel H I hg hs)) := by
  intro z hz
  rw [scalar_cone_flux_radial c H I hs hz]
  have h := mark_pair_radial c H I hg hs hz
  rw [cauchy_radial_integral c I hg hs hz] at h
  linarith

/-- The certified inverse agrees almost everywhere with the explicit compact
label for each smooth monopole supported above the band center. -/
theorem scalarMonopole_label_admitted {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo I.center I.B) (hY : smoothList (scalarMonopole g) I.range) :
    B.test (scalarMonopole g) =ᵐ[volume] amplitude c.hbar (scalarMonopoleLabel H I hg hs) ∧
      B.Admitted (scalarMonopole g) :=
  scalarMonopole_admitted B hg hs hY (scalarMonopole_flux c H I hg hs)

/-- The prescribed modular price is attained by a geometrically admitted
scalar monopole at every positive layer thickness. -/
theorem exists_admitted_scalar_monopole {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ Y, layer I d M Y ∧ B.Admitted Y ∧ Canonical.FlatCone.monopole Y :=
  normalized_admitted_scalar_monopole B hd hM
    (fun _ hg hs _ => scalarMonopole_flux c H I hg hs)

private theorem gram_radial_transform {a : ℝ} {G : ℝ → ℝ}
    (hG : Continuous G) (hGK : HasCompactSupport G)
    (u : Test) (hu : ∀ x : Space3, x ≠ 0 → u x = a * ((G ‖x‖ - G (-‖x‖)) / ‖x‖))
    (k : Space3) :
    transform u k = (((2 * Real.pi) ^ (-3/2 : ℝ) * a : ℝ) : ℂ) *
      ∫ r, radialPlane k r * (G r : ℂ) := by
  let v (r : ℝ) := radialPlane k r * (G r : ℂ)
  have hP : Continuous (radialPlane k) := continuous_iff_continuousAt.mpr
    fun r => (radialPlane_hasDeriv k r).continuousAt
  have hv : Integrable v := (hP.mul (Complex.continuous_ofReal.comp hG)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := radialPlane k) (hGK.comp_left Complex.ofReal_zero))
  have hvn : Integrable (fun r => v (-r)) := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hv
  have hsplit : (∫ r, v r) = ∫ r in Ioi (0 : ℝ), v r + v (-r) := by
    have hu : Ioi (0 : ℝ) ∪ Iio 0 = ({0} : Set ℝ)ᶜ := by
      ext r
      simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
    have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := disjoint_left.mpr fun _ hp hn => lt_asymm (mem_Ioi.mp hp) (mem_Iio.mp hn)
    have hNeg : (∫ r in Ioi (0 : ℝ), v (-r)) = ∫ r in Iio (0 : ℝ), v r := by
      simpa only [neg_zero, integral_Iic_eq_integral_Iio] using integral_comp_neg_Ioi 0 v
    calc
      (∫ r, v r) = ∫ r in Ioi (0 : ℝ) ∪ Iio 0, v r := by
        rw [hu, restrict_compl_singleton]
      _ = (∫ r in Ioi (0 : ℝ), v r) + ∫ r in Iio (0 : ℝ), v r :=
        setIntegral_union hdis measurableSet_Iio hv.integrableOn hv.integrableOn
      _ = _ := by rw [← hNeg, ← integral_add hv.integrableOn hvn.integrableOn]
  have hi : Integrable (fun x => plane (-k) x * (u x : ℂ)) := by
    have hU : Integrable (fun x : Space3 => (u x : ℂ)) :=
      Complex.ofRealCLM.integrable_comp (u.integrable (μ := volume))
    apply hU.norm.mono'
      ((plane_continuous (-k)).mul (Complex.continuous_ofReal.comp u.continuous)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖plane (-k) x * (u x : ℂ)‖ ≤ ‖(u x : ℂ)‖
      rw [norm_mul, plane_norm, one_mul]
  unfold transform
  have he : (fun x => Complex.exp (-Complex.I * (⟪k,x⟫_ℝ : ℂ)) * (u x : ℂ)) =
      fun x => plane (-k) x * (u x : ℂ) := by
    funext x
    simp only [plane, cis, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [he, polar_complex hi, hsplit]
  rw [← integral_const_mul (((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) : ℂ),
    ← integral_const_mul ((((2 * Real.pi) ^ (-3/2 : ℝ)) * a : ℝ) : ℂ)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have hAng (n : Angle) : ‖r • n.val‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hr'.le, mul_one]
  have hU (n : Angle) : u (r • n.val) = a * ((G r - G (-r)) / r) := by
    have hn : r • n.val ≠ 0 := norm_ne_zero_iff.mp ((hAng n).trans_ne hr'.ne')
    rw [hu _ hn, hAng]
  simp_rw [hU, integral_mul_const]
  have hPlane : (∫ n : Angle, plane (-k) (r • n.val) ∂solid) = sphereMoment 0 k r := by
    have hEq (n : Angle) : plane (-k) (r • n.val) = plane k ((-r) • n.val) := by
      unfold plane
      rw [neg_smul, inner_neg_left, inner_neg_right]
    simp_rw [hEq]
    rw [← sphereMoment_zero_even k r]
    simp only [sphereMoment, pow_zero, one_mul]
  rw [hPlane]
  dsimp only [v]
  rw [radialPlane_odd k r, radialPlane]
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr hr'.ne')]
  ring

private theorem gram_incoming_radial (k : Space3) (r : ℝ) :
    (‖k‖ : ℂ) * radialPlane k r + Complex.I * radialPlaneD k r =
      Complex.I * (solid.real univ : ℂ) * cis (-‖k‖ * r) := by
  have hc := radialCharacteristic_const k (-r) 0
  rw [show -‖k‖ * -r = ‖k‖ * r by ring, mul_zero] at hc
  have hZero : radialCharacteristic k 0 = (solid.real univ : ℂ) := by
    simp [radialCharacteristic, radialPlaneD, radialPlane, sphereMoment, plane, cis, measureReal_def]
  rw [hZero, show cis 0 = 1 by simp [cis], one_mul] at hc
  have hUnit : cis (-‖k‖ * r) * cis (‖k‖ * r) = 1 := by
    rw [← cis_add_arg, show -‖k‖ * r + ‖k‖ * r = 0 by ring]
    simp [cis]
  have h := congrArg (fun z => cis (-‖k‖ * r) * z) hc
  rw [← mul_assoc, hUnit, one_mul, radialCharacteristic, radialPlaneD_even k r,
    radialPlane_odd k r] at h
  calc
    _ = Complex.I * (radialPlaneD k r + Complex.I * (‖k‖ : ℂ) * -radialPlane k r) := by
      linear_combination (‖k‖ : ℂ) * radialPlane k r * Complex.I_sq
    _ = _ := by rw [h]; ring

private theorem gram_transform1_compact {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hs : tsupport g ⊆ Icc 0 T) (ξ : ℝ) :
    transform1 g ξ = (∫ t, cis (-ξ*t) * (g t : ℂ)) / Real.sqrt (2*Real.pi) := by
  unfold transform1
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop T] with R hR
  have hr0 : 0 < R := hT.trans_lt hR
  congr 1
  have hRle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hRle]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hs' : t ∉ tsupport g := fun h =>
    ht ⟨(neg_lt_zero.mpr hr0).trans_le (hs h).1, (hs h).2.trans hR.le⟩
  rw [image_eq_zero_of_notMem_tsupport hs', Complex.ofReal_zero, mul_zero]

private theorem gram_radialPlaneD_continuous (k : Space3) : Continuous (radialPlaneD k) := by
  unfold radialPlaneD
  exact (continuous_iff_continuousAt.mpr fun t => (sphereMoment_hasDeriv 0 k t).continuousAt).add
    (Complex.continuous_ofReal.mul
      (continuous_iff_continuousAt.mpr fun t => (sphereMoment_hasDeriv 1 k t).continuousAt))

private theorem gram_radial_ibp {G G' : ℝ → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (hd : ∀ r, HasDerivAt G (G' r) r) {T : ℝ} (hT : 0 < T)
    (hzero : ∀ r, T ≤ |r| → G r = 0 ∧ G' r = 0) (k : Space3) :
    (∫ r, radialPlane k r * (G' r : ℂ)) = -∫ r, radialPlaneD k r * (G r : ℂ) := by
  have hP : Continuous (radialPlane k) := continuous_iff_continuousAt.mpr
    fun r => (radialPlane_hasDeriv k r).continuousAt
  have hD : Continuous (radialPlaneD k) := gram_radialPlaneD_continuous k
  have hset {f : ℝ → ℂ} (hf : ∀ r, T ≤ |r| → f r = 0) :
      (∫ r, f r) = ∫ r in (-T)..T, f r := by
    have hTle : -T ≤ T := by linarith
    rw [intervalIntegral.integral_of_le hTle, integral_Ioc_eq_integral_Ioo]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    exact hf r (le_of_not_gt fun h => hr (abs_lt.mp h))
  have hL : G (-T) = 0 := (hzero _ (by rw [abs_neg, abs_of_pos hT])).1
  have hR : G T = 0 := (hzero _ (by rw [abs_of_pos hT])).1
  rw [hset (f := fun r => radialPlane k r * (G' r : ℂ))
    (fun r hr => by simp [(hzero r hr).2]),
    hset (f := fun r => radialPlaneD k r * (G r : ℂ))
    (fun r hr => by simp [(hzero r hr).1])]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hP.continuousOn (Complex.continuous_ofReal.comp hG).continuousOn
    (fun r _ => radialPlane_hasDeriv k r) (fun r _ => (hd r).ofReal_comp)
    (hD.intervalIntegrable (-T) T)
    ((Complex.continuous_ofReal.comp hG').intervalIntegrable (-T) T)
  simpa only [Function.comp_apply, hL, hR, Complex.ofReal_zero, mul_zero, sub_self, zero_sub] using h

private theorem gram_transform_amplitude (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (k : Space3) :
    amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs) k sc =
      ((4 * H.atMode scalarMonopoleMode 0 : ℝ) : ℂ) * Complex.I *
        cis (‖k‖ * (2 * I.center)) * transform1 g (2 * ‖k‖) /
        Real.sqrt (2 * c.hbar * ‖k‖) := by
  let T := 2 * I.center
  let A := H.atMode scalarMonopoleMode 0
  let G (r : ℝ) := g (I.center + r/2)
  let G' (r : ℝ) := deriv g (I.center + r/2) / 2
  let W := scalarMonopoleFullBandLabel H I hg hs
  let N : ℝ := (2 * Real.pi) ^ (-3/2 : ℝ)
  have hC : 0 < I.center := I.inside.1.trans I.inside.2
  have hT : 0 < T := by dsimp [T]; positivity
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hzeroAux (f : ℝ → ℝ) (hf : tsupport f ⊆ I.range) (r : ℝ) (hr : T ≤ |r|) :
      f (I.center + r/2) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    rcases le_or_gt 0 r with hp | hn
    · rw [abs_of_nonneg hp] at hr
      have hh := (hf h).2
      dsimp [T] at hr hB
      linarith
    · rw [abs_of_neg hn] at hr
      have hh := (hf h).1
      dsimp [T] at hr
      linarith
  have hzero (r : ℝ) (hr : T ≤ |r|) : G r = 0 ∧ G' r = 0 := by
    refine ⟨hzeroAux g hs r hr, ?_⟩
    change deriv g (I.center + r/2) / 2 = 0
    rw [hzeroAux (deriv g) (tsupport_deriv_subset.trans hs) r hr, zero_div]
  have hArg : Continuous (fun r : ℝ => I.center + r/2) := by fun_prop
  have hG : Continuous G := hg.continuous.comp hArg
  have hG' : Continuous G' := ((hg.continuous_deriv (by simp)).comp
    (by fun_prop : Continuous (fun r : ℝ => I.center + r/2))).div_const 2
  have hd (r : ℝ) : HasDerivAt G (G' r) r := by
    have h := ((hg.differentiable (by simp) (I.center+r/2)).hasDerivAt.comp r
      (((hasDerivAt_id' r).div_const 2).const_add I.center))
    simpa only [G, G', div_eq_mul_inv, Function.comp_def, one_mul] using h
  have hGK : HasCompactSupport G := HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T))
    (fun r hr => (hzero r (le_of_not_gt (fun h => hr (Ioo_subset_Icc_self (abs_lt.mp h))))).1)
  have hG'K : HasCompactSupport G' := HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T))
    (fun r hr => (hzero r (le_of_not_gt (fun h => hr (Ioo_subset_Icc_self (abs_lt.mp h))))).2)
  have hW := (scalarMonopoleFullBandLabel_data c H I hg hs).2.2
  have hU (p : Space3) (hp : p ≠ 0) :
      W.1.2 p = A * ((G ‖p‖ - G (-‖p‖)) / ‖p‖) := by
    have hq : W.1.2 p = _ :=
      (congrFun (Canonical.CarrierLabels.readLabel c W sc).1 p).symm.trans (hW p hp).1
    simpa only [A, G, neg_div, ← sub_eq_add_neg] using hq
  have hV (p : Space3) (hp : p ≠ 0) :
      W.2.2 p = -A * ((G' ‖p‖ - G' (-‖p‖)) / ‖p‖) := by
    have hp' : W.2.2 p = _ :=
      (congrFun (Canonical.CarrierLabels.readLabel c W sc).2 p).symm.trans (hW p hp).2
    rw [hp']
    simp only [A, G', neg_div, ← sub_eq_add_neg]
    ring
  have h1 := gram_radial_transform hG hGK W.1.2 hU k
  have h2 := gram_radial_transform hG' hG'K W.2.2 hV k
  rw [gram_radial_ibp hG hG' hd hT hzero] at h2
  have hp : Continuous (radialPlane k) := continuous_iff_continuousAt.mpr
    fun r => (radialPlane_hasDeriv k r).continuousAt
  have hD : Continuous (radialPlaneD k) := gram_radialPlaneD_continuous k
  have hpI : Integrable (fun r => radialPlane k r * (G r : ℂ)) :=
    (hp.mul (Complex.continuous_ofReal.comp hG)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := radialPlane k) (hGK.comp_left Complex.ofReal_zero))
  have hdI : Integrable (fun r => radialPlaneD k r * (G r : ℂ)) :=
    (hD.mul (Complex.continuous_ofReal.comp hG)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := radialPlaneD k) (hGK.comp_left Complex.ofReal_zero))
  have hsG : tsupport g ⊆ Icc 0 T := fun t ht => ⟨hA.le.trans (hs ht).1.le, (hs ht).2.le.trans hB.le⟩
  let f (t : ℝ) := cis (-(2 * ‖k‖) * t) * (g t : ℂ)
  have haf : (∫ r, cis (-‖k‖ * r) * (G r : ℂ)) =
      (2 : ℂ) * cis (‖k‖ * T) * (∫ t, f t) := by
    have h (r : ℝ) : cis (-‖k‖ * r) * (G r : ℂ) =
        cis (‖k‖ * T) * f ((1/2)*r+I.center) := by
      unfold f G
      rw [show (1/2)*r+I.center = I.center+r/2 by ring, ← mul_assoc, ← cis_add_arg]
      congr 2
      dsimp [T]
      ring
    simp_rw [h]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => f (s + I.center)),
      integral_add_right_eq_self]
    norm_num [Complex.real_smul]
    ring
  have hsum : (‖k‖ : ℂ) * (∫ r, radialPlane k r * (G r : ℂ)) +
      Complex.I * (∫ r, radialPlaneD k r * (G r : ℂ)) =
        Complex.I * (solid.real univ : ℂ) *
          ((2 : ℂ) * cis (‖k‖ * T) * (∫ t, f t)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hpI.const_mul _) (hdI.const_mul _), ← haf, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      change (‖k‖ : ℂ) * (radialPlane k r * (G r : ℂ)) +
        Complex.I * (radialPlaneD k r * (G r : ℂ)) =
          (Complex.I * (solid.real univ : ℂ)) * (cis (-‖k‖ * r) * (G r : ℂ))
      calc
        _ = ((‖k‖ : ℂ) * radialPlane k r + Complex.I * radialPlaneD k r) * (G r : ℂ) := by ring
        _ = _ := by rw [gram_incoming_radial]; ring
  change ((‖k‖ : ℂ) * transform W.1.2 k + Complex.I * transform W.2.2 k) / _ = _
  rw [h1, h2, gram_transform1_compact hT.le hsG]
  apply congrArg (fun q => q / (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ))
  have he : (‖k‖ : ℂ) * (((N * A : ℝ) : ℂ) * ∫ r, radialPlane k r * (G r : ℂ)) +
      Complex.I * (((N * -A : ℝ) : ℂ) * -(∫ r, radialPlaneD k r * (G r : ℂ))) =
      ((N * A : ℝ) : ℂ) * ((‖k‖ : ℂ) * (∫ r, radialPlane k r * (G r : ℂ)) +
        Complex.I * (∫ r, radialPlaneD k r * (G r : ℂ))) := by
    push_cast
    ring
  rw [he, hsum, show solid.real univ = 4 * Real.pi from QG.Geometry.angular_mass]
  have hp : 0 < 2 * Real.pi := by positivity
  have hn : N * (4*Real.pi) * 2 * Real.sqrt (2*Real.pi) = 4 := by
    rw [Real.sqrt_eq_rpow, show (4 * Real.pi) = 2 * (2*Real.pi) by ring]
    calc
      _ = 4 * ((2*Real.pi) ^ (-3/2 : ℝ) * (2*Real.pi) ^ (1 : ℝ) *
          (2*Real.pi) ^ (1/2 : ℝ)) := by dsimp [N]; rw [Real.rpow_one]; ring
      _ = 4 := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  have hCoeff : ((N * (4*Real.pi) * 2 : ℝ) : ℂ) = (4 : ℂ) / Real.sqrt (2*Real.pi) := by
    apply (eq_div_iff hsqrt).mpr
    exact_mod_cast hn
  change ((N * A : ℝ) : ℂ) *
    (Complex.I * (↑(4 * Real.pi) : ℂ) * (2 * cis (‖k‖ * T) * (∫ t, f t))) =
      (↑(4 * A) : ℂ) * Complex.I * cis (‖k‖ * T) * ((∫ t, f t) / _)
  calc
    _ = (((N * (4 * Real.pi) * 2 : ℝ) : ℂ)) * (A : ℂ) *
        Complex.I * cis (‖k‖ * T) * (∫ t, f t) := by
      push_cast
      ring
    _ = _ := by
      rw [hCoeff]
      push_cast
      ring

private theorem gram_monopole_tensors_zero (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (k : Space3) (i j : Axis) :
    amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hs) k (tt i j) = 0 := by
  simp [amplitude, scalarMonopoleFullBandLabel, fourierSlice, tt, transform]

private theorem gram_monopole_pair_integral {f g : Amp}
    (hf : ∀ k i j, f k (tt i j) = 0) :
    pairAmp f g = ∫ k, conj (f k sc) * g k sc := by
  unfold pairAmp
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
    intro b _ hb
    rcases b with ⟨i,j⟩ | b
    · rw [show (Sum.inl (i,j) : Component) = tt i j from rfl, hf, map_zero, zero_mul]
    · exact False.elim (hb (by cases b; rfl))

/-- The reconstructed compact scalar monopoles have the full complex marked
Gram, with the certified unitary one-dimensional Fourier normalization. -/
theorem scalarMonopoleFullBand_gram (c : Constants) (H : Harmonics) (I : Band)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ I.range)
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ I.range) :
    pairAmp (amplitude c.hbar (scalarMonopoleFullBandLabel H I hf hfs))
      (amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hgs)) =
        2 * modeFourierPair (transformShape (scalarMonopole f))
          (transformShape (scalarMonopole g)) scalarMonopoleMode / c.hbar := by
  let A := H.atMode scalarMonopoleMode 0
  let M := solid.real univ
  let F := amplitude c.hbar (scalarMonopoleFullBandLabel H I hf hfs)
  let G := amplitude c.hbar (scalarMonopoleFullBandLabel H I hg hgs)
  let Q (ξ : ℝ) := (ξ : ℂ) * conj (transform1 f ξ) * transform1 g ξ
  have hAF := (scalarMonopoleFullBandLabel_data c H I hf hfs).1
  have hAG := (scalarMonopoleFullBandLabel_data c H I hg hgs).1
  have hi : Integrable (fun k => conj (F k sc) * G k sc) :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hAF.1 sc)).integrable_mul (hAG.1 sc))
  have hA : A^2 * M = 1 := by
    have h := H.orthogonal scalarMonopoleMode.degree scalarMonopoleMode.degree
      scalarMonopoleMode.component scalarMonopoleMode.component
    simp only [eq_self, and_self, ite_true] at h
    change (∫ n : Angle, H.atMode scalarMonopoleMode n.val *
      H.atMode scalarMonopoleMode n.val ∂solid) = 1 at h
    simp_rw [degreeZero_harmonic_eq H] at h
    rw [integral_const, smul_eq_mul] at h
    change M * (A * A) = 1 at h
    rwa [pow_two, mul_comm]
  have hTerm (r : ℝ) (hr : 0 < r) (n : Angle) :
      conj (F (r • n.val) sc) * G (r • n.val) sc =
      ((8*A^2/c.hbar : ℝ) : ℂ) / (r : ℂ) * (conj (transform1 f (2*r)) * transform1 g (2*r)) := by
    have hAng : ‖r • n.val‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hr.le, mul_one]
    let phase := Complex.I * cis (r * (2*I.center))
    have hPhaseNorm : ‖phase‖ = 1 := by
      change ‖Complex.I * cis (r * (2*I.center))‖ = 1
      rw [norm_mul, Complex.norm_I, one_mul]
      exact Complex.norm_exp_I_mul_ofReal _
    have hPhase : conj phase * phase = 1 := by
      rw [Complex.conj_mul', hPhaseNorm]
      norm_num
    have hq : 0 < 2*c.hbar*r := mul_pos (mul_pos (by norm_num) c.quantum) hr
    have hden : ((Real.sqrt (2*c.hbar*r) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hq).ne'
    have hC : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hSq : ((Real.sqrt (2*c.hbar*r) : ℝ) : ℂ)^2 = 2 * (c.hbar : ℂ) * (r : ℂ) := by
      exact_mod_cast Real.sq_sqrt hq.le
    dsimp only [F, G]
    rw [gram_transform_amplitude, gram_transform_amplitude, hAng]
    let d : ℂ := Real.sqrt (2*c.hbar*r)
    let K : ℂ := (4 * A : ℝ)
    let U := transform1 f (2*r)
    let V := transform1 g (2*r)
    change conj ((K * Complex.I * cis (r*(2*I.center))) * U / d) *
      ((K * Complex.I * cis (r*(2*I.center))) * V / d) = _
    rw [show K * Complex.I * cis (r * (2*I.center)) = K * phase by simp only [phase, mul_assoc] ]
    have hcK : conj K = K := Complex.conj_ofReal _
    have hcd : conj d = d := Complex.conj_ofReal _
    have hdenEq : d ≠ 0 := hden
    have hSqEq : d^2 = 2 * (c.hbar : ℂ) * (r : ℂ) := hSq
    calc
      _ = (K^2 / d^2) * (conj phase * phase) * (conj U * V) := by
        simp only [map_div₀, map_mul, hcK, hcd]
        field_simp [hdenEq]
      _ = _ := by
        rw [hPhase, mul_one, hSqEq]
        dsimp only [K, U, V]
        push_cast
        field_simp [hR, hC]
        ring
  change pairAmp F G = _
  rw [gram_monopole_pair_integral (gram_monopole_tensors_zero c H I hf hfs), polar_complex hi]
  have hOuter : (∫ r in Ioi (0 : ℝ), (r : ℂ)^2 *
      ∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
        (4 / (c.hbar : ℂ)) * ∫ r in Ioi (0 : ℝ), Q (2*r) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    have hInner : (∫ n : Angle, conj (F (r • n.val) sc) * G (r • n.val) sc ∂solid) =
        (M : ℂ) * (((8 * A^2 / c.hbar : ℝ) : ℂ) / (r : ℂ) *
          (conj (transform1 f (2*r)) * transform1 g (2*r))) := by
      simp_rw [hTerm r hr', integral_const, Complex.real_smul]
      rfl
    dsimp only
    rw [hInner]
    have hA' : (A : ℂ)^2 * (M : ℂ) = 1 := by exact_mod_cast hA
    let Z := conj (transform1 f (2*r)) * transform1 g (2*r)
    have hQ : Q (2*r) = (2 : ℂ) * (r : ℂ) * Z := by
      dsimp only [Q, Z]
      push_cast
      ring
    rw [hQ]
    change (r : ℂ)^2 * ((M : ℂ) *
      ((((8 * A^2 / c.hbar : ℝ) : ℂ) / (r : ℂ)) * Z)) =
        (4 / (c.hbar : ℂ)) * ((2 : ℂ) * (r : ℂ) * Z)
    have hC : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
    calc
      _ = (8 / (c.hbar : ℂ)) * ((A : ℂ)^2 * (M : ℂ)) * (r : ℂ) * Z := by
        push_cast
        field_simp [hC, hR]
      _ = _ := by rw [hA', mul_one]; ring
  rw [hOuter, integral_comp_mul_left_Ioi Q 0 (by norm_num : (0 : ℝ) < 2)]
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, modeFourierPair,
    transformShape_scalarMonopole, scalarMonopole_at_mode, Q]
  ring

/-- The scalar degree-one row with its actual sky component. -/
def scalarDipoleMode (i : Fin 3) : ModeIndex := ⟨.scalar, 1, i, by simp⟩

/-- A differentiable degree-one harmonic is its own derivative at the origin. -/
theorem scalarDipole_linear (H : Harmonics) (i : Fin 3) (x : Space3) :
    fderiv ℝ (H.atMode (scalarDipoleMode i)) 0 x = H.atMode (scalarDipoleMode i) x := by
  let Y := H.atMode (scalarDipoleMode i)
  have hs : ContDiff ℝ 1 Y := H.smooth 1 i 1
  have hY : DifferentiableAt ℝ Y 0 := hs.differentiable (by decide) 0
  have hF : HasFDerivAt Y (fderiv ℝ Y 0) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact hY.hasFDerivAt
  have h := hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const x)
  have hLine : (Y ∘ fun t : ℝ => t • x) = fun t : ℝ => t * Y x := by
    funext t
    simpa only [Y, Function.comp_apply, scalarDipoleMode, Harmonics.atMode, pow_one] using
      H.homogeneous 1 i t x
  rw [hLine] at h
  have h' := (hasDerivAt_id' (0 : ℝ)).mul_const (Y x)
  simpa only [one_smul, one_mul] using h.deriv.symm.trans h'.deriv

/-- The spherical plane projection in the actual degree-one harmonic. -/
def scalarDipolePlane (H : Harmonics) (i : Fin 3) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, (H.atMode (scalarDipoleMode i) n.val : ℂ) * plane k (r • n.val) ∂solid

private theorem monopole_angular_product (k : Space3) (r : ℝ) :
    2 * (‖k‖ : ℂ) * (r : ℂ) * sphereMoment 0 k r =
      Complex.I * (solid.real univ : ℂ) *
        (cis (-‖k‖ * r) - cis (‖k‖ * r)) := by
  have hp := gram_incoming_radial k r
  have hn := gram_incoming_radial k (-r)
  rw [radialPlane_odd k r, radialPlaneD_even k r,
    show -‖k‖ * -r = ‖k‖ * r by ring] at hn
  unfold radialPlane at hp hn
  linear_combination hp - hn

private theorem monopole_angular_reparametrize (k q : Space3) {r : ℝ}
    (hr : 0 < r) (hk : k ≠ 0) (hq : q ≠ 0) :
    sphereMoment 0 q r = sphereMoment 0 k (r * ‖q‖ / ‖k‖) := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hpos : ‖k‖ * (r * ‖q‖ / ‖k‖) = ‖q‖ * r := by
    field_simp
  have hneg : -‖k‖ * (r * ‖q‖ / ‖k‖) = -‖q‖ * r := by
    rw [neg_mul, hpos, neg_mul]
  have hp := monopole_angular_product q r
  have hq' := monopole_angular_product k (r * ‖q‖ / ‖k‖)
  have hc : (‖k‖ : ℂ) * (↑(r * ‖q‖ / ‖k‖) : ℂ) = (‖q‖ : ℂ) * (r : ℂ) := by
    exact_mod_cast hpos
  rw [hneg, hpos, mul_assoc (2 : ℂ) (‖k‖ : ℂ), hc, ← mul_assoc] at hq'
  have h := hp.trans hq'.symm
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hnq))
      (Complex.ofReal_ne_zero.mpr hr.ne')) h

private theorem sphereMoment_momentum_deriv (a k : Space3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => sphereMoment 0 (k + t • a) r)
      (Complex.I * (r : ℂ) *
        ∫ n : Angle, (⟪a, n.val⟫_ℝ : ℂ) * plane k (r • n.val) ∂solid) 0 := by
  let F (t : ℝ) (n : Angle) := plane (k + t • a) (r • n.val)
  let D (t : ℝ) (n : Angle) :=
    (Complex.I * (r : ℂ)) * (⟪a, n.val⟫_ℝ : ℂ) * F t n
  have hf (t : ℝ) : Continuous (F t) :=
    (plane_continuous _).comp (by fun_prop : Continuous (fun n : Angle => r • n.val))
  have hd (t : ℝ) : Continuous (D t) := by
    unfold D
    exact (continuous_const.mul (by fun_prop :
      Continuous (fun n : Angle => (⟪a, n.val⟫_ℝ : ℂ)))).mul (hf t)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := solid)
    (F := F) (F' := D) (bound := fun _ => |r| * ‖a‖)
    (univ_mem (f := 𝓝 (0 : ℝ))) (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd 0).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · simp only [sphereMoment, pow_zero, one_mul]
    convert h using 1
    simp only [D, F, zero_smul, add_zero, mul_assoc, integral_const_mul]
  · exact ae_of_all _ fun n t _ => by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      have ha : |⟪a,n.val⟫_ℝ| ≤ ‖a‖ := by
        simpa [hn] using abs_real_inner_le_norm a n.val
      simpa [D, F, norm_mul, plane_norm, Complex.norm_real, Real.norm_eq_abs]
        using mul_le_mul_of_nonneg_left ha (abs_nonneg r)
  · exact ae_of_all _ fun n t _ => by
      let B := r * ⟪k,n.val⟫_ℝ
      let M := r * ⟪a,n.val⟫_ℝ
      have he (s : ℝ) : ⟪k + s • a, r • n.val⟫_ℝ = B + M * s := by
        simp only [B, M, real_inner_smul_right, inner_add_left, real_inner_smul_left]
        ring
      have h := (QG.Scalar.Barriers.hasDerivAt_cis M t).const_mul (cis B)
      convert h using 1
      · funext s
        rw [show F s n = cis ⟪k + s • a, r • n.val⟫_ℝ from rfl, he, cis_add_arg]
      · unfold D
        rw [show F t n = cis ⟪k + t • a, r • n.val⟫_ℝ from rfl, he, cis_add_arg]
        unfold M
        push_cast
        ring

private theorem affine_momentum_norm_deriv (a k : Space3) (hk : k ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖k + t • a‖) (⟪a,k⟫_ℝ / ‖k‖) 0 := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have h := (hasStrictFDerivAt_norm_sq k).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hline : HasDerivAt (fun t : ℝ => k + t • a) a 0 := by
    simpa only [Pi.add_def, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add k
  have h0 : k + (0 : ℝ) • a = k := by simp
  rw [← h0] at h
  have h' := h.comp_hasDerivAt (0 : ℝ) hline
  change HasDerivAt (fun t : ℝ => ‖k + t • a‖) _ 0 at h'
  convert h' using 1
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat]
  rw [real_inner_comm k a, h0]
  field_simp

/-- Momentum differentiation of the monopole angular integral gives the
plane-wave integral in the actual degree-one harmonic. -/
theorem scalarDipolePlane_moment (H : Harmonics) (i : Fin 3) {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    scalarDipolePlane H i k r =
      (-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) *
        sphereMoment 1 k r := by
  let L := fderiv ℝ (H.atMode (scalarDipoleMode i)) 0
  let a := (InnerProductSpace.toDual ℝ Space3).symm L
  have ha (x : Space3) : ⟪a,x⟫_ℝ = H.atMode (scalarDipoleMode i) x :=
    (InnerProductSpace.toDual_symm_apply (x := x) (y := L)).trans (scalarDipole_linear H i x)
  have hInt := sphereMoment_momentum_deriv a k r
  simp_rw [ha] at hInt
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  let m (t : ℝ) := r * ‖k + t • a‖ / ‖k‖
  have hm0 : m 0 = r := by
    simp [m, hn]
  have hm : HasDerivAt m (r * (⟪a,k⟫_ℝ / ‖k‖) / ‖k‖) 0 :=
    ((affine_momentum_norm_deriv a k hk).const_mul r).div_const ‖k‖
  have hChain := (sphereMoment_hasDeriv 0 k (m 0)).scomp (0 : ℝ) hm
  have hEvt : (fun t : ℝ => sphereMoment 0 (k + t • a) r) =ᶠ[𝓝 (0 : ℝ)]
      fun t => sphereMoment 0 k (m t) := by
    have h0 : k + (0 : ℝ) • a ≠ 0 := by simpa using hk
    have hcont : Continuous (fun t : ℝ => k + t • a) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_ne h0] with t ht
    exact monopole_angular_reparametrize k (k + t • a) hr hk ht
  rw [hm0, Nat.zero_add, ha] at hChain
  have he := hInt.deriv.symm.trans (hEvt.deriv_eq.trans hChain.deriv)
  change Complex.I * (r : ℂ) * scalarDipolePlane H i k r = _ at he
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnc : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  simp only [Complex.real_smul] at he
  push_cast at he
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hrc)
  rw [he]
  field_simp [hnc]
  linear_combination (H.atMode (scalarDipoleMode i) k : ℂ) *
    sphereMoment 1 k r * Complex.I_sq

/-- The degree-one projection after the radial measure conjugation. -/
theorem scalarDipolePlane_radial (H : Harmonics) (i : Fin 3) {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * scalarDipolePlane H i k r =
      (-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) *
        (radialPlaneD k r - radialPlane k r / (r : ℂ)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [scalarDipolePlane_moment H i hk hr]
  unfold radialPlaneD radialPlane
  rw [mul_comm (r : ℂ) (sphereMoment 0 k r), mul_div_cancel_right₀ _ hrc, add_sub_cancel_left]
  ring

private theorem dipole_cis_split (t : ℝ) :
    cis t = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  rw [cis, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem dipole_monopole_radial_sin (k : Space3) (r : ℝ) :
    (‖k‖ : ℂ) * radialPlane k r = (solid.real univ : ℂ) * (Real.sin (‖k‖ * r) : ℂ) := by
  have h := monopole_angular_product k r
  rw [show -‖k‖ * r = -(‖k‖ * r) by ring, dipole_cis_split, dipole_cis_split,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at h
  unfold radialPlane
  linear_combination h / 2 -
    (solid.real univ : ℂ) * (Real.sin (‖k‖ * r) : ℂ) * Complex.I_sq

private theorem dipole_monopole_radial_cos (k : Space3) (r : ℝ) :
    radialPlaneD k r = (solid.real univ : ℂ) * (Real.cos (‖k‖ * r) : ℂ) := by
  have hp := gram_incoming_radial k r
  have hn := gram_incoming_radial k (-r)
  rw [radialPlane_odd k r, radialPlaneD_even k r,
    show -‖k‖ * -r = ‖k‖ * r by ring, dipole_cis_split] at hn
  rw [show -‖k‖ * r = -(‖k‖ * r) by ring, dipole_cis_split,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hp
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (hp + hn) / 2

/-- The full-solid-angle degree-one plane-wave integral has the spherical
Bessel factor `sin z / z² - cos z / z` at `z = ‖k‖ * r`. -/
theorem scalarDipolePlane_bessel (H : Harmonics) (i : Fin 3) {k : Space3} (hk : k ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    let z := ‖k‖ * r
    scalarDipolePlane H i k r =
      (solid.real univ : ℂ) * Complex.I * (↑(H.atMode (scalarDipoleMode i) k / ‖k‖) : ℂ) *
        (↑(Real.sin z / z^2 - Real.cos z / z) : ℂ) := by
  let z := ‖k‖ * r
  change scalarDipolePlane H i k r =
    (solid.real univ : ℂ) * Complex.I * (↑(H.atMode (scalarDipoleMode i) k / ‖k‖) : ℂ) *
      (↑(Real.sin z / z^2 - Real.cos z / z) : ℂ)
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hS : radialPlane k r =
      (solid.real univ : ℂ) * (Real.sin z : ℂ) / (‖k‖ : ℂ) := by
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact dipole_monopole_radial_sin k r
  have hC : radialPlaneD k r = (solid.real univ : ℂ) * (Real.cos z : ℂ) :=
    dipole_monopole_radial_cos k r
  apply mul_left_cancel₀ hrc
  rw [scalarDipolePlane_radial H i hk hr, hS, hC]
  push_cast
  have hz : (z : ℂ) = (‖k‖ : ℂ) * (r : ℂ) := by simp [z]
  rw [hz]
  field_simp [hn, hrc]
  ring

private def dipoleRaise (k : Space3) (r : ℝ) : ℂ :=
  radialPlaneD k r - radialPlane k r / (r : ℂ)

private def dipoleRaiseD (k : Space3) (r : ℝ) : ℂ :=
  -(‖k‖ : ℂ)^2 * radialPlane k r - dipoleRaise k r / (r : ℂ)

private theorem dipoleRaise_hasDeriv (k : Space3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (dipoleRaise k) (dipoleRaiseD k r) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq := (radialPlane_hasDeriv k r).div (hasDerivAt_id' r).ofReal_comp hr'
  have h := (radialPlaneD_hasDeriv k hr).sub hq
  apply h.congr_deriv
  simp only [dipoleRaiseD, dipoleRaise, Complex.ofReal_one, mul_one]
  field_simp [hr']

private theorem dipoleRaiseD_hasDeriv (k : Space3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (dipoleRaiseD k)
      ((2 / (r : ℂ)^2 - (‖k‖ : ℂ)^2) * dipoleRaise k r) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq := (dipoleRaise_hasDeriv k hr).div (hasDerivAt_id' r).ofReal_comp hr'
  have h := ((radialPlane_hasDeriv k r).const_mul (-(‖k‖ : ℂ)^2)).sub hq
  apply h.congr_deriv
  simp only [dipoleRaiseD, dipoleRaise, Complex.ofReal_one, mul_one]
  field_simp [hr']
  ring

/-- The marked degree-one plane projection solves the regular radial
Helmholtz equation with the centrifugal potential (2/r^2). -/
theorem scalarDipolePlane_radial_equation (H : Harmonics) (i : Fin 3) {k : Space3}
    (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    let u := fun t : ℝ => (t : ℂ) * scalarDipolePlane H i k t
    deriv (deriv u) r = (2 / (r : ℂ)^2 - (‖k‖ : ℂ)^2) * u r := by
  let u := fun t : ℝ => (t : ℂ) * scalarDipolePlane H i k t
  let C := -Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2
  have he : ∀ t > (0 : ℝ), u t = C * dipoleRaise k t :=
    fun t ht => scalarDipolePlane_radial H i hk ht
  have hd (t : ℝ) (ht : 0 < t) : deriv u t = C * dipoleRaiseD k t := by
    have hae : u =ᶠ[𝓝 t] fun s => C * dipoleRaise k s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact he s hs
    exact hae.deriv_eq.trans (((dipoleRaise_hasDeriv k ht).const_mul C).deriv)
  have hae : deriv u =ᶠ[𝓝 r] fun t => C * dipoleRaiseD k t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact hd t ht
  change deriv (deriv u) r = (2 / (r : ℂ)^2 - (‖k‖ : ℂ)^2) * u r
  rw [hae.deriv_eq, ((dipoleRaiseD_hasDeriv k hr).const_mul C).deriv, he r hr]
  ring

/-- The conjugated degree-one mode along the flat cone with tip at time T. -/
def scalarDipoleConeKernel (H : Harmonics) (i : Fin 3) (k : Space3) (T r : ℝ) : ℂ :=
  cis (-‖k‖ * (T - r)) * ((r : ℂ) * scalarDipolePlane H i k r)

/-- The outgoing characteristic of the monopole radial plane at the fixed mark.
Its argument is a signed Cauchy radius. -/
def scalarDipoleMarkCharacteristic (k : Space3) (x : ℝ) : ℂ :=
  radialCharacteristic k x

private theorem dipole_mark_characteristic_eq (k : Space3) (x : ℝ) :
    scalarDipoleMarkCharacteristic k x = (solid.real univ : ℂ) * cis (‖k‖ * x) := by
  have h := radialCharacteristic_const k x 0
  have hzero : radialCharacteristic k 0 = (solid.real univ : ℂ) := by
    simp [radialCharacteristic, radialPlaneD, radialPlane, sphereMoment, plane, cis, measureReal_def]
  rw [mul_zero, show cis 0 = 1 by simp [cis], one_mul, hzero] at h
  have hu : cis (‖k‖ * x) * cis (-‖k‖ * x) = 1 := by
    rw [← cis_add_arg, show ‖k‖ * x + -‖k‖ * x = 0 by ring]
    simp [cis]
  have hh := congrArg (fun z => cis (‖k‖ * x) * z) h
  rw [← mul_assoc, hu, one_mul] at hh
  exact hh.trans (mul_comm _ _)

private theorem dipole_mark_characteristic_hasDeriv (k : Space3) (x : ℝ) :
    HasDerivAt (scalarDipoleMarkCharacteristic k)
      ((Complex.I * (‖k‖ : ℂ)) * scalarDipoleMarkCharacteristic k x) x := by
  rw [show scalarDipoleMarkCharacteristic k = _ from funext (dipole_mark_characteristic_eq k)]
  simpa only [mul_left_comm] using
    (QG.Scalar.Barriers.hasDerivAt_cis ‖k‖ x).const_mul (solid.real univ : ℂ)

private theorem dipole_mark_shift (k : Space3) (T r x : ℝ) :
    cis (-‖k‖ * (T - r)) * scalarDipoleMarkCharacteristic k x =
      scalarDipoleMarkCharacteristic k (r - T + x) := by
  simp_rw [dipole_mark_characteristic_eq]
  rw [mul_left_comm, ← cis_add_arg]
  congr 2
  ring

private def dipoleMonopoleCone (k : Space3) (T r : ℝ) : ℂ :=
  cis (-‖k‖ * (T - r)) * radialPlane k r

private theorem dipole_monopole_cone_eq (k : Space3) (hk : k ≠ 0) (T r : ℝ) :
    dipoleMonopoleCone k T r =
      (scalarDipoleMarkCharacteristic k (2*r-T) - scalarDipoleMarkCharacteristic k (-T)) /
        (2 * (Complex.I * (‖k‖ : ℂ))) := by
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  apply (eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hn))).mpr
  have hm : radialPlane k r * (2 * (Complex.I * (‖k‖ : ℂ))) =
      scalarDipoleMarkCharacteristic k r - scalarDipoleMarkCharacteristic k (-r) := by
    unfold scalarDipoleMarkCharacteristic radialCharacteristic
    rw [radialPlane_odd k r, radialPlaneD_even k r]
    ring
  unfold dipoleMonopoleCone
  rw [mul_assoc, hm, mul_sub, dipole_mark_shift, dipole_mark_shift,
    show r - T + r = 2*r-T by ring, show r - T + -r = -T by ring]

private theorem scalarDipoleConeKernel_eq (H : Harmonics) (i : Fin 3) {k : Space3}
    (hk : k ≠ 0) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    scalarDipoleConeKernel H i k T r =
      (-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) *
        (scalarDipoleMarkCharacteristic k (2*r-T) -
          (Complex.I * (‖k‖ : ℂ) + 1 / (r : ℂ)) * dipoleMonopoleCone k T r) := by
  have hh := dipole_mark_shift k T r r
  rw [show r - T + r = 2*r-T by ring] at hh
  unfold scalarDipoleMarkCharacteristic radialCharacteristic at hh
  unfold scalarDipoleConeKernel dipoleMonopoleCone scalarDipoleMarkCharacteristic radialCharacteristic
  rw [scalarDipolePlane_radial H i hk hr, ← hh]
  ring

/-- The derivative along the degree-one cone reads a characteristic at the
signed Cauchy radius and one fixed endpoint. Both reads use the original mark. -/
theorem scalarDipoleConeKernel_hasDerivAt (H : Harmonics) (i : Fin 3) {k : Space3}
    (hk : k ≠ 0) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scalarDipoleConeKernel H i k T)
      ((-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) *
        ((Complex.I * (‖k‖ : ℂ) - 1 / (r : ℂ)) * scalarDipoleMarkCharacteristic k (2*r-T) +
          ((scalarDipoleMarkCharacteristic k (2*r-T) - scalarDipoleMarkCharacteristic k (-T)) /
            (2 * (Complex.I * (‖k‖ : ℂ)))) / (r : ℂ)^2)) r := by
  let C := -Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq : HasDerivAt (fun t : ℝ => 2*t-T) 2 r := by
    simpa only [mul_one] using (((hasDerivAt_id' r).const_mul 2).sub_const T)
  have hE := (dipole_mark_characteristic_hasDeriv k (2*r-T)).scomp r hq
  have hA := ((hasDerivAt_id' r).ofReal_comp.inv hn).const_add (Complex.I * (‖k‖ : ℂ))
  have hV : HasDerivAt (dipoleMonopoleCone k T) (scalarDipoleMarkCharacteristic k (2*r-T)) r :=
    radialPlane_cone_deriv k T r
  have h := (hE.sub (hA.mul hV)).const_mul C
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change C * _ = C * _
    rw [← dipole_monopole_cone_eq k hk T r, one_div]
    simp only [Complex.real_smul, Complex.ofReal_ofNat, Complex.ofReal_one, Pi.inv_apply]
    ring
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    simpa only [C, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, one_div] using
      scalarDipoleConeKernel_eq H i hk T hs

/-- The local signed-radius weight for the fixed-mark characteristic, including
the separate read at signed radius `-T`. -/
def scalarDipoleMarkWeight (k : Space3) (T : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  let r := (x + T) / 2
  let E := scalarDipoleMarkCharacteristic k
  show ℂ from -((↑(deriv g r) : ℂ) * E x) / 2 +
    (-1 / (r : ℂ) * E x + ((E x - E (-T)) / (2 * (Complex.I * (‖k‖ : ℂ)))) /
      (r : ℂ)^2) * (g r : ℂ)

/-- A compact degree-one cone pairing on the full positive ray, reduced to
one finite signed interval at the physical mark. -/
theorem scalarDipoleConeKernel_signedFlux (H : Harmonics) (i : Fin 3) {k : Space3}
    (hk : k ≠ 0) (I : Band) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ), deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ)) =
      ((-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) / 2) *
        ∫ x in (-T)..T, scalarDipoleMarkWeight k T g x := by
  let T := 2 * I.center
  let C := -Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2
  let J := Complex.I * (‖k‖ : ℂ)
  let A := I.A
  let B := I.B
  let E := scalarDipoleMarkCharacteristic k
  let F (r : ℝ) := E (2*r-T)
  let V (r : ℝ) : ℂ := g r
  let D (r : ℝ) : ℂ := ↑(deriv g r)
  let R (r : ℝ) := (-1 / (r : ℂ) * F r + ((F r - E (-T)) / (2 * J)) /
    (r : ℂ)^2) * V r
  let M := scalarDipoleMarkWeight k T g
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hA : 0 < A := by unfold A Band.A; linarith [I.inside.2]
  have hB : B < T := by unfold B Band.B T; linarith [I.inside.2]
  have hAB : A < B := by unfold A B Band.A Band.B; linarith [I.inside.1]
  have hvzero {r : ℝ} (hr : r ∉ Ioo A B) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport fun hh => hr (hs hh)
  have hdzero {r : ℝ} (hr : r ∉ Ioo A B) : deriv g r = 0 :=
    image_eq_zero_of_notMem_tsupport fun hh => hr (hs (tsupport_deriv_subset hh))
  have hvc : Continuous V := Complex.continuous_ofReal.comp hg.continuous
  have hdc : Continuous D := Complex.continuous_ofReal.comp (hg.continuous_deriv (by simp))
  have hv (r : ℝ) : HasDerivAt V (D r) r := ((hg.differentiable (by decide) r).hasDerivAt).ofReal_comp
  have hf (r : ℝ) : HasDerivAt F ((2 * J) * F r) r := by
    have hq : HasDerivAt (fun t : ℝ => 2*t-T) 2 r := by
      simpa only [mul_one] using (((hasDerivAt_id' r).const_mul 2).sub_const T)
    have h := (dipole_mark_characteristic_hasDeriv k (2*r-T)).scomp r hq
    simpa only [F, E, J, Function.comp_def, Complex.real_smul, Complex.ofReal_ofNat, mul_assoc] using h
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
  have hdcI : IntervalIntegrable D volume A B := hdc.intervalIntegrable _ _
  have hfcI : IntervalIntegrable (fun r => (2 * J) * F r) volume A B :=
    (continuous_const.mul hfc).intervalIntegrable _ _
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hvc.continuousOn hfc.continuousOn (fun r _ => hv r) (fun r _ => hf r) hdcI hfcI
  have hVA : V A = 0 := by simp [V, hvzero (show A ∉ Ioo A B by simp)]
  have hVB : V B = 0 := by simp [V, hvzero (show B ∉ Ioo A B by simp)]
  simp only [hVA, hVB, zero_mul, sub_self, zero_sub] at hIBP
  have hrc : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
  have hn (r : ℝ) (hr : r ∈ [[A,B]]) : (r : ℂ) ≠ 0 := by
    rw [uIcc_of_le hAB.le] at hr
    exact Complex.ofReal_ne_zero.mpr (hA.trans_le hr.1).ne'
  have hRc : ContinuousOn R [[A,B]] := by
    exact (((continuous_const.continuousOn.div hrc.continuousOn hn).mul hfc.continuousOn).add
      (((hfc.sub continuous_const).div_const _).continuousOn.div (hrc.pow 2).continuousOn
        (fun r hr => pow_ne_zero _ (hn r hr)))).mul hvc.continuousOn
  have hRI : IntervalIntegrable R volume A B := hRc.intervalIntegrable
  have hL : IntervalIntegrable (fun r => V r * ((2 * J) * F r) / 2) volume A B :=
    ((hvc.mul (continuous_const.mul hfc)).div_const _).intervalIntegrable _ _
  have hL' : IntervalIntegrable (fun r => -(D r * F r) / 2) volume A B :=
    (((hdc.mul hfc).neg).div_const _).intervalIntegrable _ _
  have hCut :
      (∫ r in Ioi (0 : ℝ), deriv (scalarDipoleConeKernel H i k T) r * V r) =
        ∫ r in A..B, deriv (scalarDipoleConeKernel H i k T) r * V r := by
    rw [intervalIntegral.integral_of_le hAB.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hr => hA.trans hr.1)
    intro r hr
    have hz := hvzero (fun hh => hr.2 ⟨hh.1, hh.2.le⟩)
    simp [V, hz]
  have hPoint (r : ℝ) (hr : r ∈ uIcc A B) :
      deriv (scalarDipoleConeKernel H i k T) r * V r =
        C * (V r * ((2 * J) * F r) / 2 + R r) := by
    rw [uIcc_of_le hAB.le] at hr
    rw [(scalarDipoleConeKernel_hasDerivAt H i hk T (hA.trans_le hr.1)).deriv]
    dsimp only [C, J, F, R, E]
    ring
  have hDensity (r : ℝ) : -(D r * F r) / 2 + R r = M (2*r-T) := by
    unfold M scalarDipoleMarkWeight
    rw [show (2*r-T+T)/2 = r by ring]
  have hSigned :
      (∫ x in (-T)..T, M x) = ∫ x in (2*A-T)..(2*B-T), M x := by
    have hax : -T ≤ 2*A-T := by linarith
    have hbx : 2*B-T ≤ T := by linarith
    have habx : 2*A-T ≤ 2*B-T := by linarith
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      intervalIntegral.integral_of_le habx]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (fun _ hx => ⟨hax.trans_lt hx.1, hx.2.trans hbx⟩)
    intro x hx
    have hout : (x+T)/2 ∉ Ioo A B := by
      intro hin
      apply hx.2
      constructor <;> linarith [hin.1, hin.2]
    simp [M, scalarDipoleMarkWeight, hvzero hout, hdzero hout]
  change (∫ r in Ioi (0 : ℝ), deriv (scalarDipoleConeKernel H i k T) r * V r) =
    C / 2 * ∫ x in (-T)..T, M x
  rw [hCut, intervalIntegral.integral_congr hPoint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hL hRI, intervalIntegral.integral_div, hIBP,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add hL' hRI]
  simp_rw [hDensity, sub_eq_add_neg (2 * _) T]
  rw [intervalIntegral.integral_comp_mul_add M (by norm_num : (2 : ℝ) ≠ 0) (-T)]
  rw [hSigned]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [div_eq_mul_inv]
  ring

/-- The marked Cauchy center is inside the signed ray and the reciprocal
factors in the marked integrand are regular there. -/
theorem scalarDipoleMarkWeight_continuousAt_center (k : Space3) {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ContinuousAt (scalarDipoleMarkWeight k T g) 0 := by
  let ρ (x : ℝ) := (x + T) / 2
  let E := scalarDipoleMarkCharacteristic k
  have hρ : Continuous ρ := by unfold ρ; fun_prop
  have hρc : Continuous (fun x => (ρ x : ℂ)) := Complex.continuous_ofReal.comp hρ
  have hρ0 : (ρ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [ρ]; positivity)
  have he : Continuous E := continuous_iff_continuousAt.mpr fun x =>
    (dipole_mark_characteristic_hasDeriv k x).continuousAt
  have hgc : Continuous (fun x => (g (ρ x) : ℂ)) :=
    Complex.continuous_ofReal.comp (hg.continuous.comp hρ)
  have hdc : Continuous (fun x => (↑(deriv g (ρ x)) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hg.continuous_deriv (by simp)).comp hρ)
  have hfirst : ContinuousAt (fun x => -((↑(deriv g (ρ x)) : ℂ) * E x) / 2) 0 :=
    ((hdc.mul he).neg.div_const _).continuousAt
  have hloc : ContinuousAt (fun x => -1 / (ρ x : ℂ) * E x) 0 :=
    (continuousAt_const.div hρc.continuousAt hρ0).mul he.continuousAt
  have hend : ContinuousAt (fun x => ((E x - E (-T)) / (2 * (Complex.I * (‖k‖ : ℂ)))) /
      (ρ x : ℂ)^2) 0 :=
    (((he.sub continuous_const).div_const _).continuousAt.div
      (hρc.pow 2).continuousAt (pow_ne_zero _ hρ0))
  exact hfirst.add ((hloc.add hend).mul hgc.continuousAt)


/-- The unperturbed trace of a scalar mode on the cone based at the fixed
physical mark. -/
def flatScalarModeTrace (c : Constants)
    (H : Harmonics) (I : Band) (z : Amp) (j : ModeIndex) (t : ℝ) : ℝ :=
  t * readScalar H j (fun n =>
    position (freeFlight (2 * I.center - t) (toEnergy c z)) sc (t • n))

private def dipoleWeight (H : Harmonics) (i : Fin 3) (n : Angle) : ℂ :=
  (H.atMode (scalarDipoleMode i) n.val : ℂ)

private def dipoleWeightBound (H : Harmonics) (i : Fin 3) : ℝ :=
  ‖fderiv ℝ (H.atMode (scalarDipoleMode i)) 0‖

private theorem dipoleWeight_continuous (H : Harmonics) (i : Fin 3) :
    Continuous (dipoleWeight H i) := by
  have h : ContDiff ℝ 1 (H.atMode (scalarDipoleMode i)) := H.smooth 1 i 1
  exact Complex.continuous_ofReal.comp (h.continuous.comp continuous_subtype_val)

private theorem dipoleWeight_le (H : Harmonics) (i : Fin 3) (n : Angle) :
    ‖dipoleWeight H i n‖ ≤ dipoleWeightBound H i := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  let L := fderiv ℝ (H.atMode (scalarDipoleMode i)) 0
  simpa only [dipoleWeight, dipoleWeightBound, Complex.norm_real, ← scalarDipole_linear H i n.val,
    ← show L = _ from rfl] using (L.le_opNorm n.val).trans_eq (by rw [hn, mul_one])

private def dipoleMoment (H : Harmonics) (i : Fin 3) (m : ℕ) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, dipoleWeight H i n * (phaseSlope k n ^ m * plane k (r • n.val)) ∂solid

private theorem dipoleMoment_zero (H : Harmonics) (i : Fin 3) (k : Space3) (r : ℝ) :
    dipoleMoment H i 0 k r = scalarDipolePlane H i k r := by
  simp only [dipoleMoment, scalarDipolePlane, dipoleWeight, pow_zero, one_mul]

private theorem dipoleMoment_integrand_le (H : Harmonics) (i : Fin 3) (m : ℕ)
    (k : Space3) (r : ℝ) (n : Angle) :
    ‖dipoleWeight H i n * (phaseSlope k n ^ m * plane k (r • n.val))‖ ≤
      dipoleWeightBound H i * ‖k‖ ^ m := by
  simp only [norm_mul, norm_pow, plane_norm, mul_one]
  exact mul_le_mul (dipoleWeight_le H i n)
    (pow_le_pow_left₀ (norm_nonneg _) (phaseSlope_le k n) m) (by positivity) (by
      unfold dipoleWeightBound; positivity)

private theorem dipoleMoment_le (H : Harmonics) (i : Fin 3) (m : ℕ)
    (k : Space3) (r : ℝ) :
    ‖dipoleMoment H i m k r‖ ≤ dipoleWeightBound H i * ‖k‖ ^ m * solid.real univ := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (dipoleMoment_integrand_le H i m k r))

private theorem continuous_dipoleMoment (H : Harmonics) (i : Fin 3) (m : ℕ) :
    Continuous (fun p : Space3 × ℝ => dipoleMoment H i m p.1 p.2) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let F (p : Space3 × ℝ) (n : Angle) :=
    dipoleWeight H i n * (phaseSlope p.1 n ^ m * plane p.1 (p.2 • n.val))
  have pc (p : Space3 × ℝ) : Continuous (F p) := by
    unfold F phaseSlope plane cis
    exact (dipoleWeight_continuous H i).mul (by fun_prop)
  have nc (n : Angle) : Continuous (fun p => F p n) := by unfold F phaseSlope plane cis; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => dipoleWeightBound H i * (‖p.1‖ + 1) ^ m)
    (Eventually.of_forall fun q => (pc q).aestronglyMeasurable) _ (integrable_const _)
    (ae_of_all _ fun n => (nc n).continuousAt)
  have hc : Continuous (fun p : Space3 × ℝ => ‖p.1‖) := continuous_fst.norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (lt_add_one ‖p.1‖)] with q hq
  exact ae_of_all _ fun n => (dipoleMoment_integrand_le H i m q.1 q.2 n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq.le m) (norm_nonneg _))

private theorem dipoleMoment_hasDeriv (H : Harmonics) (i : Fin 3) (m : ℕ)
    (k : Space3) (r : ℝ) :
    HasDerivAt (dipoleMoment H i m k) (dipoleMoment H i (m+1) k r) r := by
  let F (u : ℝ) (n : Angle) := dipoleWeight H i n * (phaseSlope k n ^ m * plane k (u • n.val))
  let D (u : ℝ) (n : Angle) := dipoleWeight H i n * (phaseSlope k n ^ (m+1) * plane k (u • n.val))
  have hf (u : ℝ) : Continuous (F u) := by
    unfold F phaseSlope plane cis
    exact (dipoleWeight_continuous H i).mul (by fun_prop)
  have hd (u : ℝ) : Continuous (D u) := by
    unfold D phaseSlope plane cis
    exact (dipoleWeight_continuous H i).mul (by fun_prop)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := solid)
    (F := F) (F' := D) (bound := fun _ => dipoleWeightBound H i * ‖k‖ ^ (m+1))
    (univ_mem) (Eventually.of_forall fun u => (hf u).aestronglyMeasurable)
    ((hf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd r).aestronglyMeasurable
    (ae_of_all _ fun n t _ => dipoleMoment_integrand_le H i (m+1) k t n)
    (integrable_const _) (ae_of_all _ fun n t _ => by
      have h := ((QG.Scalar.Barriers.hasDerivAt_cis ⟪k,n.val⟫_ℝ t).const_mul
        (phaseSlope k n ^ m)).const_mul (dipoleWeight H i n)
      simpa only [F, D, plane, phaseSlope, inner_smul_right, RCLike.ofReal_real_eq_id,
        id_eq, mul_comm, pow_succ, mul_assoc, mul_left_comm] using h)).2

private def dipoleConeKernelD (H : Harmonics) (i : Fin 3) (k : Space3) (T r : ℝ) : ℂ :=
  phaseTime k (T-r) * (dipoleMoment H i 0 k r + (r : ℂ) *
    (dipoleMoment H i 1 k r + (Complex.I * (‖k‖ : ℂ)) * dipoleMoment H i 0 k r))

private theorem dipoleConeKernel_hasDeriv_direct (H : Harmonics) (i : Fin 3)
    (k : Space3) (T r : ℝ) :
    HasDerivAt (scalarDipoleConeKernel H i k T) (dipoleConeKernelD H i k T r) r := by
  have ha : HasDerivAt (fun t : ℝ => T-t) (-1) r := by
    simpa only [Pi.sub_apply] using ((hasDerivAt_id' r).const_sub T)
  have hp := (QG.Scalar.Barriers.hasDerivAt_cis (-‖k‖) (T-r)).scomp r ha
  have hs := (hasDerivAt_id' r).ofReal_comp.mul (dipoleMoment_hasDeriv H i 0 k r)
  have h := hp.mul hs
  have he : scalarDipoleConeKernel H i k T =
      fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * dipoleMoment H i 0 k t) := by
    funext t
    rw [scalarDipoleConeKernel, dipoleMoment_zero]
  rw [he]
  apply h.congr_deriv
  simp only [dipoleConeKernelD, phaseTime, Function.comp_apply, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_one, Nat.zero_add, Pi.mul_apply]
  ring

private theorem continuous_dipoleConeKernel (H : Harmonics) (i : Fin 3) (T : ℝ) :
    Continuous (fun p : Space3 × ℝ => scalarDipoleConeKernel H i p.1 T p.2) := by
  have hp : Continuous (fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) :=
    phaseTime_continuous.comp (by fun_prop : Continuous (fun p : Space3 × ℝ => (p.1, T-p.2)))
  simp only [scalarDipoleConeKernel, ← dipoleMoment_zero]
  change Continuous ((fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) *
    ((Complex.ofReal ∘ Prod.snd) * fun p => dipoleMoment H i 0 p.1 p.2))
  exact hp.mul ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_dipoleMoment H i 0))

private theorem continuous_dipoleConeKernelD (H : Harmonics) (i : Fin 3) (T : ℝ) :
    Continuous (fun p : Space3 × ℝ => dipoleConeKernelD H i p.1 T p.2) := by
  have hp : Continuous (fun p : Space3 × ℝ => phaseTime p.1 (T-p.2)) :=
    phaseTime_continuous.comp (by fun_prop : Continuous (fun p : Space3 × ℝ => (p.1, T-p.2)))
  have hi : Continuous (fun p : Space3 × ℝ => Complex.I * (‖p.1‖ : ℂ)) := by fun_prop
  exact hp.mul ((continuous_dipoleMoment H i 0).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_dipoleMoment H i 1).add (hi.mul (continuous_dipoleMoment H i 0)))))

private theorem dipoleConeKernelD_le (H : Harmonics) (i : Fin 3) (k : Space3)
    (T r R : ℝ) (hr : |r| ≤ R) :
    ‖dipoleConeKernelD H i k T r‖ ≤
      (1 + 2 * R * ‖k‖) * dipoleWeightBound H i * solid.real univ := by
  have hM : 0 ≤ dipoleWeightBound H i := norm_nonneg _
  have hs : 0 ≤ solid.real univ := measureReal_nonneg
  have h0 : ‖dipoleMoment H i 0 k r‖ ≤ dipoleWeightBound H i * solid.real univ := by
    simpa using dipoleMoment_le H i 0 k r
  have h1 : ‖dipoleMoment H i 1 k r‖ ≤ dipoleWeightBound H i * ‖k‖ * solid.real univ := by
    simpa using dipoleMoment_le H i 1 k r
  unfold dipoleConeKernelD
  rw [norm_mul, phaseTime_norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hN : ‖Complex.I * (‖k‖ : ℂ) * dipoleMoment H i 0 k r‖ ≤
      ‖k‖ * (dipoleWeightBound H i * solid.real univ) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg k)]
    exact mul_le_mul_of_nonneg_left h0 (norm_nonneg k)
  calc
    _ ≤ dipoleWeightBound H i * solid.real univ +
        R * (dipoleWeightBound H i * ‖k‖ * solid.real univ +
          ‖k‖ * (dipoleWeightBound H i * solid.real univ)) := by
      exact add_le_add h0 (mul_le_mul hr ((norm_add_le _ _).trans (add_le_add h1 hN))
        (norm_nonneg _) ((abs_nonneg r).trans hr))
    _ = _ := by ring

private theorem inverseReal_dipole_integral (H : Harmonics) (i : Fin 3)
    {u : Space3 → ℂ} (hu : Integrable u) (r : ℝ) :
    r * (∫ n : Angle, inverseReal u (r • n.val) * H.atMode (scalarDipoleMode i) n.val ∂solid) =
      (2 * Real.pi) ^ (-3/2 : ℝ) *
        (∫ k, ((r : ℂ) * scalarDipolePlane H i k r) * u k ∂(volume : Measure Space3)).re := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let K (k : Space3) (n : Angle) := (dipoleWeight H i n * plane k (r • n.val)) * u k
  have hk : Continuous (fun p : Space3 × Angle => dipoleWeight H i p.2 * plane p.1 (r • p.2.val)) := by
    unfold plane cis
    exact ((dipoleWeight_continuous H i).comp continuous_snd).mul (by fun_prop)
  have hK : Integrable (Function.uncurry K) ((volume : Measure Space3).prod solid) := by
    apply (hu.norm.mul_prod (integrable_const (dipoleWeightBound H i) (μ := solid))).mono'
      (hk.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_fst)
    exact ae_of_all _ fun p => by
      change ‖(dipoleWeight H i p.2 * plane p.1 (r • p.2.val)) * u p.1‖ ≤ _
      simp only [norm_mul, plane_norm, mul_one]
      rw [mul_comm ‖u p.1‖]
      exact mul_le_mul_of_nonneg_right (dipoleWeight_le H i p.2) (norm_nonneg _)
  have hpt (n : Angle) :
      inverseReal u (r • n.val) * H.atMode (scalarDipoleMode i) n.val =
        (2 * Real.pi) ^ (-3/2 : ℝ) * (∫ k, K k n ∂(volume : Measure Space3)).re := by
    unfold inverseReal
    change _ * (∫ k, plane k (r • n.val) * u k ∂(volume : Measure Space3)).re * _ = _
    simp only [K, mul_assoc, integral_const_mul, dipoleWeight, Complex.re_ofReal_mul]
    ring
  have hRe : (∫ n : Angle, (∫ k, K k n).re ∂solid) =
      (∫ n : Angle, ∫ k, K k n ∂volume ∂solid).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hK.integral_prod_right)
  have hinner (k : Space3) :
      (r : ℂ) * (∫ n : Angle, K k n ∂solid) = ((r : ℂ) * scalarDipolePlane H i k r) * u k := by
    simp only [K, ← mul_assoc, integral_mul_const, scalarDipolePlane, dipoleWeight]
  simp_rw [hpt]
  rw [integral_const_mul, hRe, ← integral_integral_swap hK, ← mul_left_comm,
    ← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [hinner]

/-- The coefficient multiplying a free scalar plane in the screened annular
probe, with the same normalization as the monopole reconstruction. -/
def scalarDipoleAnnularDensity (c : Constants) (z : Amp) (k : Space3) : ℂ :=
  annularScalar c z k

/-- Exact oscillatory superposition of the flat cone trace with Lebesgue
momentum measure and whole-sphere solid-angle projection in each kernel. -/
theorem flatScalarDipole_annular_eq (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {z : Amp} (hz : Annular z) (r : ℝ) :
    flatScalarModeTrace c H I z (scalarDipoleMode i) r =
      fourierFactor * (∫ k, scalarDipoleConeKernel H i k (2*I.center) r *
        scalarDipoleAnnularDensity c z k ∂(volume : Measure Space3)).re := by
  let s := 2 * I.center - r
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  have hp : Continuous (fun k : Space3 => phaseTime k s) :=
    continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous s
  let f (k : Space3) := phaseTime k s * annularScalar c z k
  have hi : Integrable f := integrable_of_support_ball (b := b) (hp.mul hc)
    (fun k hk => by simp only [f, hb k hk, mul_zero])
  unfold flatScalarModeTrace readScalar
  simp_rw [free_scalar_position c hz]
  have he :
      (∫ n : Angle, (2 * inverseReal f (r • n.val)) * H.atMode (scalarDipoleMode i) n.val ∂solid) =
        2 * ∫ n : Angle, inverseReal f (r • n.val) * H.atMode (scalarDipoleMode i) n.val ∂solid := by
    simp only [mul_assoc, integral_const_mul]
  change r * (∫ n : Angle, (2 * inverseReal f (r • n.val)) *
    H.atMode (scalarDipoleMode i) n.val ∂solid) = _
  rw [he, mul_left_comm, inverseReal_dipole_integral H i hi, fourierFactor, mul_assoc]
  congr 2
  apply congrArg Complex.re
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    unfold scalarDipoleConeKernel scalarDipoleAnnularDensity f phaseTime s
    ring

private theorem flatScalarDipole_annular_hasDeriv (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {z : Amp} (hz : Annular z) (r : ℝ) :
    HasDerivAt (flatScalarModeTrace c H I z (scalarDipoleMode i))
      (fourierFactor * (∫ k, dipoleConeKernelD H i k (2*I.center) r *
        scalarDipoleAnnularDensity c z k ∂(volume : Measure Space3)).re) r := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  let T := 2 * I.center
  let R := |r| + 1
  let F (t : ℝ) (k : Space3) := scalarDipoleConeKernel H i k T t * annularScalar c z k
  let D (t : ℝ) (k : Space3) := dipoleConeKernelD H i k T t * annularScalar c z k
  let C (k : Space3) := (1 + 2 * R * ‖k‖) * dipoleWeightBound H i * solid.real univ *
    ‖annularScalar c z k‖
  have hf (t : ℝ) : Continuous (F t) :=
    (continuous_spatial_slice (continuous_dipoleConeKernel H i T) t).mul hc
  have hd (t : ℝ) : Continuous (D t) :=
    (continuous_spatial_slice (continuous_dipoleConeKernelD H i T) t).mul hc
  have hC : Integrable C := by
    have h : Continuous C := by
      unfold C
      exact ((by fun_prop : Continuous (fun k : Space3 =>
        (1 + 2 * R * ‖k‖) * dipoleWeightBound H i * solid.real univ))).mul hc.norm
    exact h.integrable_of_hasCompactSupport <| HasCompactSupport.intro
      (isCompact_closedBall (0 : Space3) b) fun k hk => by
        have hk' : b < ‖k‖ := by simpa using hk
        simp [C, hb k hk']
  have hbound : ∀ᵐ k ∂(volume : Measure Space3), ∀ t ∈ Metric.ball r 1, ‖D t k‖ ≤ C k :=
    ae_of_all _ fun k t ht => by
      have htr : |t-r| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
      have htR : |t| ≤ R := by
        rw [show t = r + (t-r) by ring]
        exact (abs_add_le _ _).trans (add_le_add (le_refl _) htr.le)
      change ‖dipoleConeKernelD H i k T t * annularScalar c z k‖ ≤ C k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (dipoleConeKernelD_le H i k T t R htR) (norm_nonneg _)
  have hi : Integrable (F r) := integrable_of_support_ball (b := b) (hf r)
    (fun k hk => by simp only [F, hb k hk, mul_zero])
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := C) (Metric.ball_mem_nhds r zero_lt_one)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) hi
    (hd r).aestronglyMeasurable hbound hC
    (ae_of_all _ fun k t _ => (dipoleConeKernel_hasDeriv_direct H i k T t).mul_const
      (annularScalar c z k))).2
  have he : flatScalarModeTrace c H I z (scalarDipoleMode i) =
      fun t => fourierFactor * (∫ k, F t k ∂(volume : Measure Space3)).re :=
    funext fun t => flatScalarDipole_annular_eq c H I i hz t
  rw [he]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h).const_mul fourierFactor


/-- The signed-Cauchy kernel paired against a compact cone profile, with the
fixed endpoint read included in `scalarDipoleMarkWeight`. -/
def scalarDipoleSignedBandKernel (H : Harmonics) (i : Fin 3) (k : Space3)
    (I : Band) (g : ℝ → ℝ) : ℂ :=
  let T := 2 * I.center
  ((-Complex.I * (H.atMode (scalarDipoleMode i) k : ℂ) / (‖k‖ : ℂ)^2) / 2) *
    ∫ x in (-T)..T, scalarDipoleMarkWeight k T g x

/-- The compact degree-one flux for every annular probe on the entire positive
cone ray, expressed by signed Cauchy radii at the original physical mark. -/
theorem flatScalarDipole_annular_signedFlux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {z : Amp} (hz : Annular z) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) :
    let f := fun r => deriv (flatScalarModeTrace c H I z
      (scalarDipoleMode i)) r * g r
    IntegrableOn f (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), f r) =
        fourierFactor * (∫ k, scalarDipoleSignedBandKernel H i k I g *
          scalarDipoleAnnularDensity c z k ∂(volume : Measure Space3)).re := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  let T := 2 * I.center
  let μ := (volume : Measure Space3)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (k : Space3) (r : ℝ) := (dipoleConeKernelD H i k T r * annularScalar c z k) * (g r : ℂ)
  have hFc : Continuous (Function.uncurry F) :=
    ((continuous_dipoleConeKernelD H i T).mul (hc.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hg.continuous.comp continuous_snd))
  have hP : Integrable (Function.uncurry F) (μ.prod (volume : Measure ℝ)) := by
    apply hFc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) b).prod isCompact_Icc)
    intro p hp
    change ¬(p.1 ∈ Metric.closedBall (0 : Space3) b ∧ p.2 ∈ Icc I.A I.B) at hp
    by_cases hk : b < ‖p.1‖
    · simp [F, Function.uncurry, hb p.1 hk]
    · have hr : p.2 ∉ Icc I.A I.B := fun h => hp ⟨by simpa using le_of_not_gt hk, h⟩
      have h0 : g p.2 = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hr (Ioo_subset_Icc_self (hs h)))
      simp [F, Function.uncurry, h0]
  have hPn : Integrable (Function.uncurry F) (μ.prod ν) :=
    hP.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hi : Integrable (fun r => ∫ k, F k r ∂μ) ν := hPn.integral_prod_right
  have hRe : Integrable (fun r => fourierFactor * (∫ k, F k r ∂μ).re) ν :=
    (Complex.reCLM.integrable_comp hi).const_mul _
  have htime (r : ℝ) :
      deriv (flatScalarModeTrace c H I z (scalarDipoleMode i)) r * g r =
        fourierFactor * (∫ k, F k r ∂μ).re := by
    rw [(flatScalarDipole_annular_hasDeriv c H I i hz r).deriv]
    simp only [F, μ, scalarDipoleAnnularDensity, integral_mul_const]
    rw [mul_comm _ (g r : ℂ), Complex.re_ofReal_mul]
    ring
  have hspace (k : Space3) :
      (∫ r, F k r ∂ν) = scalarDipoleSignedBandKernel H i k I g *
        scalarDipoleAnnularDensity c z k := by
    by_cases hk : k = 0
    · subst k
      simp [F, scalarDipoleAnnularDensity, annularScalar]
    · have hF : F k = fun r => (deriv (scalarDipoleConeKernel H i k T) r * (g r : ℂ)) *
          annularScalar c z k := by
        funext r
        rw [(dipoleConeKernel_hasDeriv_direct H i k T r).deriv]
        unfold F
        ring
      rw [hF, integral_mul_const]
      exact congrArg (· * annularScalar c z k) (scalarDipoleConeKernel_signedFlux H i hk I hg hs)
  constructor
  · change Integrable _ ν
    simpa only [htime] using hRe
  · simp_rw [htime]
    change (∫ r, fourierFactor * (∫ k, F k r ∂μ).re ∂ν) =
      fourierFactor * (∫ k, scalarDipoleSignedBandKernel H i k I g *
        scalarDipoleAnnularDensity c z k ∂μ).re
    have hI := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_eq_complex_re] at hI
    rw [integral_const_mul, hI, ← integral_integral_swap hPn]
    simp_rw [hspace]


private theorem annular_dipole_free_scalar_continuous (c : Constants) {z : Amp} (hz : Annular z) :
    Continuous (fun p : ScalarModel.Four => position (freeFlight p.1 (toEnergy c z)) sc p.2) := by
  obtain ⟨hc, b, _, hb⟩ := annularScalar_cutoff c hz
  let F (p : ScalarModel.Four) (k : Space3) := plane k p.2 * (phaseTime k p.1 * annularScalar c z k)
  have hA : Integrable (annularScalar c z) := integrable_of_support_ball hc hb
  have hFc (p : ScalarModel.Four) : Continuous (F p) := by
    have hp : Continuous (fun k : Space3 => phaseTime k p.1) :=
      continuous_spatial_slice (F := fun p => phaseTime p.1 p.2) phaseTime_continuous p.1
    unfold F plane cis
    exact (by fun_prop : Continuous (fun k : Space3 => Complex.exp
      (Complex.I * (⟪k,p.2⟫_ℝ : ℂ)))).mul (hp.mul hc)
  have hP (k : Space3) : Continuous (fun p : ScalarModel.Four => F p k) := by
    unfold F plane phaseTime cis
    fun_prop
  have hI : Continuous (fun p : ScalarModel.Four => ∫ k, F p k ∂(volume : Measure Space3)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_integral_filter_of_dominated_convergence (fun k => ‖annularScalar c z k‖)
      (Eventually.of_forall fun q => (hFc q).aestronglyMeasurable) _ hA.norm
      (ae_of_all _ fun k => (hP k).continuousAt)
    exact Eventually.of_forall fun q => ae_of_all _ fun k => by
      simp [F, plane_norm, phaseTime_norm]
  have he : (fun p : ScalarModel.Four => position (freeFlight p.1 (toEnergy c z)) sc p.2) =
      fun p => fourierFactor * (∫ k, F p k ∂(volume : Measure Space3)).re := by
    funext p
    rw [free_scalar_position c hz, inverseReal, fourierFactor, mul_assoc]
    rfl
  rw [he]
  exact continuous_const.mul (Complex.continuous_re.comp hI)

private theorem annular_dipole_ray_continuousAt {c : Constants} {I : Band} {z : Amp}
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (n : Angle)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (fun a => U a n.val t) 0 := by
  obtain ⟨_, _, _, h⟩ := hU.2.1
  obtain ⟨ε, hε, hreg, _⟩ := h (t + 1) (by linarith)
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hslice : ContinuousOn (fun a => U a n.val t) (Ioo (-ε) ε) := by
    have hpair : Continuous (fun a : ℝ => (a, n.val, t)) := by fun_prop
    exact (hreg 0).2.1.continuousOn.comp hpair.continuousOn
      (fun a ha => ⟨ha, show 0 < ‖n.val‖ from hn.symm ▸ zero_lt_one,
        ⟨ht.le, le_add_of_nonneg_right zero_le_one⟩⟩)
  exact hslice.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)

private theorem annular_dipole_position_smul (a : ℝ) (v : Amp) (i : Component) (p : Space3) :
    position (a • v) i p = a * position v i p := by
  have h (k : Space3) :
      (((a • v) k i + realMate (a • v) k i) / (Real.sqrt 2 * ‖k‖ : ℝ)) =
        (a : ℂ) * ((v k i + realMate v k i) / (Real.sqrt 2 * ‖k‖ : ℝ)) := by
    simp only [Pi.smul_apply, Complex.real_smul, realMate, map_mul, Complex.conj_ofReal]
    ring
  simp only [position, inverseReal, h, mul_left_comm _ (a : ℂ), integral_const_mul,
    Complex.re_ofReal_mul]
  ring

private theorem annular_dipole_hasDerivAt_amplitude_zero {F : ℝ → ℝ}
    (hF : ContinuousAt F 0) : HasDerivAt (fun a => a * F a) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Tendsto.congr' _ (hF.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := by simpa using ha
  simp [smul_eq_mul, ha']

/-- A matched annular variation of any scalar harmonic equals its undeformed
free trace evaluated on the same physical mark. -/
theorem flatScalarModeTrace_eq_profile {c : Constants} {H : Harmonics} {I : Band}
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {j : ModeIndex} (hj : j.type = .scalar) {t : ℝ} (ht : 0 < t) :
    Canonical.FlatCone.profile c H z U j t = flatScalarModeTrace c H I z j t := by
  simp only [Canonical.FlatCone.profile, transformShape, variationTrace, hj, ite_true,
    flatScalarModeTrace]
  congr 1
  unfold readScalar
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    have hc := (annular_dipole_free_scalar_continuous c hz).continuousAt.comp
      (annular_dipole_ray_continuousAt hU n ht)
    have hD := (annular_dipole_hasDerivAt_amplitude_zero hc).deriv
    simp only [Function.comp_apply] at hD
    have hpoint : U 0 n.val t = (2 * I.center - t, t • n.val) := by
      rw [hU.1]
      change (2 * I.center + t * (-1), 0 + t • n.val) = _
      simp [sub_eq_add_neg]
    dsimp only
    simp_rw [scalarPath, Canonical.FlatCone.wave, annular_dipole_position_smul]
    rw [hD, hpoint]

/-- The signed-Cauchy flux formula for the actual dipole entry of a matched
annular cone variation. -/
theorem scalarDipole_matched_annular_signedFlux (c : Constants) (H : Harmonics) (I : Band)
    (i : Fin 3) {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) :
    let f := fun r => deriv (Canonical.FlatCone.profile c H z U (scalarDipoleMode i)) r * g r
    IntegrableOn f (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), f r) =
        fourierFactor * (∫ k, scalarDipoleSignedBandKernel H i k I g *
          scalarDipoleAnnularDensity c z k ∂(volume : Measure Space3)).re := by
  have hlocal (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (Canonical.FlatCone.profile c H z U (scalarDipoleMode i)) r =
        deriv (flatScalarModeTrace c H I z (scalarDipoleMode i)) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact flatScalarModeTrace_eq_profile hz hU rfl ht
  obtain ⟨ha, hb⟩ := flatScalarDipole_annular_signedFlux c H I i hz hg hs
  exact ⟨ha.congr_fun (fun r hr => by rw [hlocal r hr]) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi (fun r hr => by rw [hlocal r hr])).trans hb⟩

end QG.Scalar.Laboratory
