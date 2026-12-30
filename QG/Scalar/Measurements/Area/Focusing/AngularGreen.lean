import QG.Scalar.Measurements.NullFaces.Flux.PatchLocality
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives

/-! Integration by parts for the ambient angular operator on the unit sphere. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped Topology ENNReal

namespace QG.Scalar.Laboratory

local instance angularGreenFiniteSolid : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance angularGreenCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem polar_ball {f : Function3} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : Space3) r, f x) =
      ∫ u in 0..r, u ^ 2 * ∫ n : Angle, f (u • n.val) ∂solid := by
  let K := ball (0 : Space3) r
  have hi : Integrable (K.indicator f) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    exact IntegrableOn.mono_set
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) r))
      ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball, polar_integral hi,
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  have h (u : ℝ) (hu : 0 < u) :
      (∫ n : Angle, K.indicator f (u • n.val) ∂solid) =
        (Iio r).indicator (fun t => ∫ n : Angle, f (t • n.val) ∂solid) u := by
    have hn (n : Angle) : u • n.val ∈ K ↔ u < r := by
      simp [K, norm_smul, Real.norm_of_nonneg hu.le, mem_sphere_zero_iff_norm.mp n.property]
    by_cases hu' : u < r
    · simp [hn, hu']
    · simp [hn, hu']
  calc
    _ = ∫ u in Ioi (0 : ℝ),
        (Iio r).indicator (fun t => t ^ 2 * ∫ n : Angle, f (t • n.val) ∂solid) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      change u ^ 2 * (∫ n : Angle, K.indicator f (u • n.val) ∂solid) = _
      rw [h u hu, indicator_mul_right]
    _ = _ := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, Ioi_inter_Iio]

private theorem solid_integral_of_zero_ball_integral {f : Function3} (hf : Continuous f)
    (hzero : ∀ r > 0, (∫ x in ball (0 : Space3) r, f x) = 0) :
    (∫ n : Angle, f n.val ∂solid) = 0 := by
  let g (r : ℝ) := r ^ 2 * ∫ n : Angle, f (r • n.val) ∂solid
  have hg : Continuous g := by
    have hcont : Continuous (fun p : ℝ × Angle => f (p.1 • p.2.val)) :=
      hf.comp (continuous_fst.smul continuous_snd.subtype_val)
    have hc := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun r (n : Angle) => f (r • n.val)) hcont isCompact_univ
    simp only [setIntegral_univ] at hc
    exact (continuous_id.pow _).mul hc
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 1)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he : (fun r => ∫ t in (0 : ℝ)..r, g t) =ᶠ[𝓝 (1 : ℝ)] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (polar_ball hf hr).symm.trans (hzero r hr)
  simpa [g] using hderiv.deriv.symm.trans (he.deriv_eq.trans (deriv_const 1 0))

private theorem coordinate_smooth (i : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun y : Space3 => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem coordinate_partial (i j : Axis) (x : Space3) :
    partialD (fun y => y j) i x = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : Space3 → ℝ) x (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, EuclideanSpace.proj, PiLp.single_apply]

private def rotationDeriv (i j : Axis) (f : Function3) (x : Space3) : ℝ :=
  x i * partialD f j x - x j * partialD f i x

private theorem rotationDeriv_smooth {f : Function3} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (i j : Axis) :
    ContDiff ℝ m (rotationDeriv i j f) :=
  ((coordinate_smooth i m).mul (partialD_smooth hf j)).sub
    ((coordinate_smooth j m).mul (partialD_smooth hf i))

private theorem rotationDeriv_mul (i j : Axis) {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rotationDeriv i j (fun y => f y * g y) x =
      f x * rotationDeriv i j g x + g x * rotationDeriv i j f x := by
  simp only [rotationDeriv, partialD_mul hf hg]
  ring

private theorem rotationDeriv_solid_integral {f : Function3} (hf : ContDiff ℝ 1 f)
    (i j : Axis) : (∫ n : Angle, rotationDeriv i j f n.val ∂solid) = 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [rotationDeriv]
  let v : Vector3 := fun k => if k = j then (fun y => y i * f y)
    else if k = i then (fun y => -(y j * f y)) else 0
  have hv : Current v := by
    intro k
    unfold v
    split_ifs
    · exact (coordinate_smooth i 1).mul hf
    · exact ((coordinate_smooth j 1).mul hf).neg
    · exact contDiff_const
  have hvdiv : divergence v = rotationDeriv i j f := by
    funext x
    unfold divergence
    have hterm (k : Axis) : partialD (v k) k x =
        (if k = j then x i * partialD f j x else 0) -
        (if k = i then x j * partialD f i x else 0) := by
      by_cases hkj : k = j
      · subst k
        simp [v, hij, Ne.symm hij, partialD_mul ((coordinate_smooth i 1).differentiable
          one_ne_zero x) (hf.differentiable one_ne_zero x), coordinate_partial]
      · by_cases hki : k = i
        · subst k
          simp only [v, hkj, ite_false, zero_sub]
          change partialD (-(fun y => y j * f y)) i x = _
          rw [partialD_neg, Pi.neg_apply, partialD_mul ((coordinate_smooth j 1).differentiable
            one_ne_zero x) (hf.differentiable one_ne_zero x), coordinate_partial]
          simp [Ne.symm hkj]
        · simp [v, hkj, hki, partialD]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, rotationDeriv]
  have hnormal (r : ℝ) (n : Angle) : normalComponent v r n = 0 := by
    have hterm (k : Axis) : n.val k * v k (r • n.val) =
        (if k = j then n.val j * (r * n.val i * f (r • n.val)) else 0) -
        (if k = i then n.val i * (r * n.val j * f (r • n.val)) else 0) := by
      by_cases hkj : k = j
      · subst k
        simp [v, Ne.symm hij, PiLp.smul_apply, smul_eq_mul]
      · by_cases hki : k = i
        · subst k
          simp [v, hkj, PiLp.smul_apply, smul_eq_mul]
        · simp [v, hkj, hki]
    simp only [normalComponent, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  apply solid_integral_of_zero_ball_integral (rotationDeriv_smooth (m := 0) hf i j).continuous
  intro r hr
  rw [← hvdiv, divergence_ball_local hv hr]
  simp [surfaceFlux, hnormal]

private theorem solid_continuous_integrable {h : Function3} (hh : Continuous h) :
    Integrable (fun n : Angle => h n.val) solid :=
  (hh.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem rotationDeriv_adjoint {f g : Function3} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i j : Axis) :
    (∫ n : Angle, f n.val * rotationDeriv i j g n.val ∂solid) =
      -(∫ n : Angle, rotationDeriv i j f n.val * g n.val ∂solid) := by
  have h := rotationDeriv_solid_integral (hf.mul hg) i j
  simp only [rotationDeriv_mul i j (hf.differentiable one_ne_zero _)
    (hg.differentiable one_ne_zero _)] at h
  have hfg : Integrable (fun n : Angle => f n.val * rotationDeriv i j g n.val) solid :=
    solid_continuous_integrable (hf.continuous.mul (rotationDeriv_smooth (m := 0) hg i j).continuous)
  have hgf : Integrable (fun n : Angle => g n.val * rotationDeriv i j f n.val) solid :=
    solid_continuous_integrable (hg.continuous.mul (rotationDeriv_smooth (m := 0) hf i j).continuous)
  rw [integral_add hfg hgf] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa only [mul_comm (rotationDeriv i j f _)] using h

private theorem rotationDeriv_sq_adjoint {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (i j : Axis) :
    (∫ n : Angle, f n.val * rotationDeriv i j (rotationDeriv i j g) n.val ∂solid) =
      ∫ n : Angle, rotationDeriv i j (rotationDeriv i j f) n.val * g n.val ∂solid := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [rotationDeriv_adjoint hf₁ (rotationDeriv_smooth (m := 1) hg i j),
    rotationDeriv_adjoint (rotationDeriv_smooth (m := 1) hf i j) hg₁, neg_neg]

private theorem rotationDeriv_sq {f : Function3} (hf : ContDiff ℝ 2 f)
    {i j : Axis} (hij : i ≠ j) (x : Space3) :
    rotationDeriv i j (rotationDeriv i j f) x =
      x i ^ 2 * partialD (partialD f j) j x + x j ^ 2 * partialD (partialD f i) i x -
        2 * x i * x j * partialD (partialD f i) j x -
        x i * partialD f i x - x j * partialD f j x := by
  have hd (i j : Axis) : DifferentiableAt ℝ (fun y => y i * partialD f j y) x :=
    ((coordinate_smooth i 1).differentiable one_ne_zero x).mul
      ((partialD_smooth (m := 1) hf j).differentiable one_ne_zero x)
  have hsub (k : Axis) :
      partialD (rotationDeriv i j f) k x =
        partialD (fun y => y i * partialD f j y) k x -
        partialD (fun y => y j * partialD f i y) k x := by
    change fderiv ℝ (fun y => y i * partialD f j y - y j * partialD f i y) x (axis k) = _
    rw [fderiv_fun_sub (hd i j) (hd j i), sub_apply]
    rfl
  have hmul (i j k : Axis) :
      partialD (fun y => y i * partialD f j y) k x =
        x i * partialD (partialD f j) k x + partialD f j x * (if i = k then 1 else 0) := by
    rw [partialD_mul ((coordinate_smooth i 1).differentiable one_ne_zero x)
      ((partialD_smooth (m := 1) hf j).differentiable one_ne_zero x), coordinate_partial]
  change x i * partialD (rotationDeriv i j f) j x -
    x j * partialD (rotationDeriv i j f) i x = _
  simp only [hsub, hmul, ite_eq_right hij, ite_eq_right (Ne.symm hij),
    ite_true, mul_zero, mul_one, add_zero]
  rw [congrFun (partialD_comm hf j i) x]
  ring

private theorem angularLaplace_eq_rotations {f : Function3} (hf : ContDiff ℝ 2 f)
    (n : Angle) :
    angularLaplace f n.val = -(
      rotationDeriv 0 1 (rotationDeriv 0 1 f) n.val +
      rotationDeriv 0 2 (rotationDeriv 0 2 f) n.val +
      rotationDeriv 1 2 (rotationDeriv 1 2 f) n.val) := by
  have hn : (∑ i : Axis, n.val i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp n.property, one_pow]
  rw [Fin.sum_univ_three] at hn
  unfold angularLaplace grad2
  simp only [Fin.sum_univ_three, rotationDeriv_sq hf (show (0 : Axis) ≠ 1 by decide),
    rotationDeriv_sq hf (show (0 : Axis) ≠ 2 by decide),
    rotationDeriv_sq hf (show (1 : Axis) ≠ 2 by decide)]
  rw [congrFun (partialD_comm hf 1 0) n.val, congrFun (partialD_comm hf 2 0) n.val,
    congrFun (partialD_comm hf 2 1) n.val]
  linear_combination hn *
    (partialD (partialD f 0) 0 n.val + partialD (partialD f 1) 1 n.val +
      partialD (partialD f 2) 2 n.val)

/-- Green symmetry for the actual solid-angle measure on the unit sphere. -/
theorem angularLaplace_solid_adjoint {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    (∫ n : Angle, f n.val * angularLaplace g n.val ∂solid) =
      ∫ n : Angle, angularLaplace f n.val * g n.val ∂solid := by
  have hcont {u : Function3} (hu : ContDiff ℝ 2 u) (i j : Axis) :
      Continuous (rotationDeriv i j (rotationDeriv i j u)) :=
    (rotationDeriv_smooth (m := 0) (rotationDeriv_smooth (m := 1) hu i j) i j).continuous
  have hfg (i j : Axis) :
      Integrable (fun n : Angle => f n.val * rotationDeriv i j (rotationDeriv i j g) n.val) solid :=
    solid_continuous_integrable (hf.continuous.mul (hcont hg i j))
  have hgf (i j : Axis) :
      Integrable (fun n : Angle => rotationDeriv i j (rotationDeriv i j f) n.val * g n.val) solid :=
    solid_continuous_integrable ((hcont hf i j).mul hg.continuous)
  have hadd {u v w : Angle → ℝ} (hu : Integrable u solid) (hv : Integrable v solid)
      (hw : Integrable w solid) :
      (∫ n : Angle, u n + v n + w n ∂solid) =
        (∫ n : Angle, u n ∂solid) + (∫ n : Angle, v n ∂solid) +
          (∫ n : Angle, w n ∂solid) := by
    simpa only [Pi.add_apply] using
      (integral_add (hu.add hv) hw).trans
        (congrArg (· + ∫ n : Angle, w n ∂solid) (integral_add hu hv))
  simp only [angularLaplace_eq_rotations hf, angularLaplace_eq_rotations hg, mul_neg,
    neg_mul, integral_neg, mul_add, add_mul, neg_inj]
  rw [hadd (hfg 0 1) (hfg 0 2) (hfg 1 2), hadd (hgf 0 1) (hgf 0 2) (hgf 1 2)]
  simp only [rotationDeriv_sq_adjoint hf hg]

/-- The ambient formula takes the eigenvalue `l(l+1)` on homogeneous harmonics. -/
theorem angularLaplace_modes (l : ℕ) (m : Fin (2 * l + 1)) (x : Space3) :
    angularLaplace (Barriers.modes.Y l m) x =
      (l : ℝ) * ((l : ℝ) + 1) * Barriers.modes.Y l m x := by
  let f := Barriers.modes.Y l m
  have hf := Barriers.modes.smooth l m 2
  have hEuler := congrFun (Barriers.euler_homogeneous (hf.differentiable (by norm_num))
    (Barriers.modes.homogeneous l m)) x
  change (∑ i, x i * partialD f i x) = (l : ℝ) * f x at hEuler
  change angularLaplace f x = (l : ℝ) * ((l : ℝ) + 1) * f x
  unfold angularLaplace
  rw [show grad2 f x = 0 from congrFun (Barriers.modes.harmonic l m) x, sub_zero, hEuler]
  cases l with
  | zero =>
    have hfconst : f = fun _ => f 0 := by
      funext y
      simpa only [zero_smul, pow_zero, one_mul] using (Barriers.modes.homogeneous 0 m 0 y).symm
    have hc (i : Axis) : partialD f i = 0 := by
      rw [hfconst]
      funext y
      simp [partialD]
    simp [hc, partialD_zero]
  | succ l =>
    have hrow (i : Axis) :
        (∑ j, x j * partialD (partialD f i) j x) = (l : ℝ) * partialD f i x := by
      simpa only [Matrix.mulVec, dotProduct, Barriers.cartesianHessian, Matrix.of_apply, mul_comm]
        using Barriers.cartesianHessian_radial hf (Barriers.modes.homogeneous (l + 1) m) x i
    simp_rw [mul_assoc, ← Finset.mul_sum, hrow, mul_left_comm _ (l : ℝ), ← Finset.mul_sum, hEuler]
    push_cast
    ring

end QG.Scalar.Laboratory
