import QG.Canonical.ProperChange
import QG.Scalar.Geometry.Spacetime.Gauge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Proper changes of chart. The global covariance identity can be applied locally by
smoothly placing its auxiliary inputs inside the actual overlap while preserving their
germs. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Canonical.ProperChange QG.Scalar.Geometry.Gauge

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def slope (t : ℝ) : ℝ := bump t + (1 - bump t) * Real.exp (-t ^ 2)

private theorem slope_smooth : ContDiff ℝ ∞ slope := by
  unfold slope
  exact bump.contDiff.add ((contDiff_const.sub bump.contDiff).mul (by fun_prop))

private theorem slope_pos (t : ℝ) : 0 < slope t := by
  unfold slope
  by_cases ht : bump t = 1
  · simp [ht]
  · have h := lt_of_le_of_ne bump.le_one ht
    exact add_pos_of_nonneg_of_pos bump.nonneg (mul_pos (sub_pos.mpr h) (Real.exp_pos _))

private theorem slope_integrable : Integrable slope := by
  have hb : Integrable (bump : ℝ → ℝ) := bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport
  have he : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine hb.add (he.mono' ?_ (ae_of_all _ fun t => ?_))
  · exact ((continuous_const.sub bump.continuous).mul (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr bump.le_one) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ bump.nonneg)

private def primitive (t : ℝ) : ℝ := ∫ s in 0..t, slope s

private theorem primitive_derivative (t : ℝ) : HasDerivAt primitive (slope t) t :=
  intervalIntegral.integral_hasDerivAt_right slope_integrable.intervalIntegrable
    slope_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    slope_smooth.continuous.continuousAt

private theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (primitive_derivative t).differentiableAt, ?_⟩
  rw [show deriv primitive = slope from funext fun t => (primitive_derivative t).deriv]
  exact slope_smooth

private theorem primitive_eq {t : ℝ} (ht : |t| ≤ 1) : primitive t = t := by
  rw [primitive, show (∫ s in 0..t, slope s) = ∫ _ in 0..t, (1 : ℝ) from ?_]
  · simp
  apply intervalIntegral.integral_congr
  intro y hy
  have hy' : |y| ≤ 1 := by
    rw [abs_le] at ht ⊢
    exact Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht hy
  have hb : bump y = 1 := by
    apply bump.one_of_mem_closedBall
    simpa [bump, Real.dist_eq] using hy'
  simp [slope, hb]

private def primitiveBound : ℝ := 1 + ∫ t, ‖slope t‖

private theorem primitiveBound_pos : 0 < primitiveBound :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => norm_nonneg _)

private theorem primitive_bound (t : ℝ) : ‖primitive t‖ < primitiveBound := by
  apply ((intervalIntegral.norm_integral_le_integral_norm_uIoc (f := slope)).trans
    (setIntegral_le_integral slope_integrable.norm (ae_of_all _ fun _ => norm_nonneg _))).trans_lt
  unfold primitiveBound
  linarith

private def shrinkReal (r t : ℝ) : ℝ := r * primitive (t / r)

private theorem shrinkReal_smooth (r : ℝ) : ContDiff ℝ ∞ (shrinkReal r) :=
  contDiff_const.mul (primitive_smooth.comp (contDiff_id.div_const r))

private theorem shrinkReal_derivative {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (shrinkReal r) (slope (t / r)) t := by
  have hd := (((primitive_derivative (t / r)).comp t ((hasDerivAt_id t).div_const r)).const_mul r)
  change HasDerivAt (shrinkReal r) (r * (slope (t / r) * (1 / r))) t at hd
  have he : r * (slope (t / r) * (1 / r)) = slope (t / r) := by
    field_simp
  rwa [he] at hd

private theorem shrinkReal_eq {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) :
    shrinkReal r t = t := by
  rw [shrinkReal, primitive_eq (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact ht)]
  field_simp

private theorem shrinkReal_bound {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖shrinkReal r t‖ < r * primitiveBound := by
  rw [shrinkReal, norm_mul, Real.norm_of_nonneg hr.le]
  exact mul_lt_mul_of_pos_left (primitive_bound _) hr

private def shrinkFour (q : Four) (r : ℝ) (p : Four) : Four :=
  q + ∑ i, shrinkReal r (coordinate i (p - q)) • unit4 i

private theorem shrinkFour_smooth (q : Four) (r : ℝ) :
    ContDiff ℝ ∞ (shrinkFour q r) := by
  unfold shrinkFour
  exact contDiff_const.add (ContDiff.sum fun i _ =>
    ((shrinkReal_smooth r).comp ((coordinate i).contDiff.comp
      (contDiff_id.sub contDiff_const))).smul contDiff_const)

private theorem shrinkFour_germ (q : Four) {r : ℝ} (hr : 0 < r) :
    shrinkFour q r =ᶠ[𝓝 q] id := by
  have hc (i : Index) : ∀ᶠ p in 𝓝 q, |coordinate i (p - q)| ≤ r := by
    apply ((continuous_abs.comp ((coordinate i).continuous.comp
      (continuous_id.sub continuous_const))).continuousAt.eventually (eventually_le_nhds ?_))
    simpa using hr
  filter_upwards [eventually_all.mpr hc] with p hp
  rw [shrinkFour]
  simp_rw [shrinkReal_eq hr (hp _), coordinate_apply, unit_expansion, id_eq]
  exact add_sub_cancel q p

private theorem coordinate_unit (i j : Index) :
    coordinate i (unit4 j) = if i = j then 1 else 0 := by
  simpa only [coordinate_apply, matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply]
    using congrArg (fun A : Tensor => A i j) matrixOf_id

private theorem shrinkFour_jacobian (q p : Four) {r : ℝ} (hr : 0 < r) :
    IsUnit (jacobian (shrinkFour q r) p).det := by
  have hfun (i : Index) : coordinate i ∘ shrinkFour q r =
      fun z => coordinate i q + shrinkReal r (coordinate i (z - q)) := by
    funext z
    simp only [shrinkFour, Function.comp_apply, map_add, map_sum, map_smul, coordinate_unit,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd (i : Index) :
      HasFDerivAt (coordinate i ∘ shrinkFour q r)
        (slope (coordinate i (p - q) / r) • coordinate i) p := by
    rw [hfun i]
    have hx : HasFDerivAt (fun z => coordinate i (z - q)) (coordinate i) p := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (coordinate i).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const q)
    exact (((shrinkReal_derivative hr (coordinate i (p - q))).comp_hasFDerivAt p hx).const_add _)
  have hj : jacobian (shrinkFour q r) p =
      Matrix.diagonal (fun i => slope (coordinate i (p - q) / r)) := by
    ext i j
    rw [← d4_coord ((shrinkFour_smooth q r).differentiable (by simp) p) i j, d4, (hd i).fderiv]
    simp only [smul_apply, smul_eq_mul, coordinate_unit, Matrix.diagonal_apply]
    split <;> simp_all
  rw [hj, Matrix.det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (slope_pos _).ne'

private theorem shrinkInto {O : Set Four} (hO : IsOpen O) {q : Four} (hq : q ∈ O) :
    ∃ s : Four → Four, Set.MapsTo s Set.univ O ∧ ContDiff ℝ ∞ s ∧
      s =ᶠ[𝓝 q] id ∧ ∀ p, IsUnit (jacobian s p).det := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO q hq
  let C : ℝ := 1 + ∑ i, ‖unit4 i‖
  have hC : 0 < C := by dsimp [C]; positivity
  let r := ε / (primitiveBound * C)
  have hr : 0 < r := div_pos hε (mul_pos primitiveBound_pos hC)
  refine ⟨shrinkFour q r, ?_, shrinkFour_smooth q r, shrinkFour_germ q hr, fun p => shrinkFour_jacobian q p hr⟩
  intro p _
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, shrinkFour, add_comm q, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans_lt
  calc
    _ ≤ ∑ i, (r * primitiveBound) * ‖unit4 i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (shrinkReal_bound hr _).le (norm_nonneg _)
    _ = (r * primitiveBound) * ∑ i, ‖unit4 i‖ := (Finset.mul_sum ..).symm
    _ < (r * primitiveBound) * C := by
      apply mul_lt_mul_of_pos_left _ (mul_pos hr primitiveBound_pos)
      dsimp [C]
      linarith
    _ = ε := by
      dsimp [r]
      field_simp [primitiveBound_pos.ne', hC.ne']

private theorem d4_germ {q : Four} {f g : Function4}
    (h : f =ᶠ[𝓝 q] g) (i : Index) : d4 f i =ᶠ[𝓝 q] d4 g i :=
  h.fderiv.fun_comp fun L => L (unit4 i)

private theorem connection_germ {q : Four} {g k : Metric4}
    (hg : g =ᶠ[𝓝 q] k) (a i j : Index) :
    (fun z => connection g z a i j) =ᶠ[𝓝 q] fun z => connection k z a i j := by
  have hd (b c i : Index) :
      d4 (fun z => g z b c) i =ᶠ[𝓝 q] d4 (fun z => k z b c) i :=
    d4_germ (hg.fun_comp fun A => A b c) i
  filter_upwards [hg, eventually_all.mpr fun b => eventually_all.mpr fun c =>
    eventually_all.mpr fun i => hd b c i] with z hz hdz
  simp only [connection, hz, hdz]

private theorem fieldEq_germ (c : Constants) {q : Four} {g k : Metric4} {φ ψ : Function4}
    (hg : g =ᶠ[𝓝 q] k) (hφ : φ =ᶠ[𝓝 q] ψ) : fieldEq c g φ q = fieldEq c k ψ q := by
  have hΓ (a i j : Index) := (connection_germ hg a i j).eq_of_nhds
  have hdΓ (a i j b : Index) := (d4_germ (connection_germ hg a i j) b).eq_of_nhds
  have hr : ricci g q = ricci k q := by
    ext i j
    simp only [ricci, Matrix.of_apply, riemann, hΓ, hdΓ]
  have hd (i : Index) := (d4_germ hφ i).eq_of_nhds
  have hdd (i j : Index) := (d4_germ (d4_germ hφ j) i).eq_of_nhds
  simp only [QG.ScalarModel.fieldEq, hg.eq_of_nhds, ein, hr, stress, hd, box, hdd, hΓ]

private theorem chart_differentiable {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) : DifferentiableAt ℝ u q :=
  ((hu.smooth 1).contDiffAt (u.open_source.mem_nhds hq)).differentiableAt_one

private theorem chart_jacobian {u : OpenPartialHomeomorph Four Four}
    (hu : SmoothChange u) {q : Four} (hq : q ∈ u.source) : IsUnit (jacobian u q).det := by
  have he : (u.symm : Four → Four) ∘ u =ᶠ[𝓝 q] id := by
    filter_upwards [u.open_source.mem_nhds hq] with z hz
    exact u.left_inv hz
  have hd := fderiv_comp q (chart_differentiable hu.symm (u.map_source hq))
    (chart_differentiable hu hq)
  rw [he.fderiv_eq, fderiv_id] at hd
  apply Matrix.isUnit_det_of_left_inverse (B := jacobian u.symm (u q))
  rw [jacobian, jacobian, ← matrixOf_comp, ← hd, matrixOf_id]

/-- The Einstein–scalar equations pull back on the certified open overlap. -/
theorem properCovariantOn {c : Constants} {Z : Development} {u : OpenPartialHomeomorph Four Four}
    {old new : Set Four} {p : Four} (hu : SmoothChange u) (h : Overlap c Z u old new p) :
    CovariantOn c Z u new := by
  intro q hq hfield
  obtain ⟨s, hs, hsmooth, hsg, hsJ⟩ := shrinkInto h.newOpen hq
  obtain ⟨t, ht, htsmooth, htg, _⟩ := shrinkInto h.oldOpen (h.maps hq)
  let U := (u : Four → Four) ∘ s
  let g : Metric4 := Z.1 ∘ t
  let φ : Function4 := Z.2 ∘ t
  have hU : ContDiff ℝ 3 U :=
    (hu.smooth 3).comp_contDiff (hsmooth.of_le (by simp)) fun z =>
      h.newSubset (hs (Set.mem_univ z))
  have hg : SmoothMatrix 2 g := fun i j =>
    (h.original.metric i j 2).comp_contDiff (htsmooth.of_le (by simp)) fun z => ht (Set.mem_univ z)
  have hφ : ContDiff ℝ 2 φ :=
    (h.original.scalar 2).comp_contDiff (htsmooth.of_le (by simp)) fun z => ht (Set.mem_univ z)
  have hsig (z : Four) := h.original.signature (t z) (ht (Set.mem_univ z))
  have hJ (z : Four) : IsUnit (jacobian U z).det := by
    have hd := chart_differentiable hu (h.newSubset (hs (Set.mem_univ z)))
    change IsUnit (matrixOf (fderiv ℝ ((u : Four → Four) ∘ s) z)).det
    rw [fderiv_comp z hd (hsmooth.differentiable (by simp) z),
      matrixOf_comp, Matrix.det_mul]
    exact (chart_jacobian hu (h.newSubset (hs (Set.mem_univ z)))).mul (hsJ z)
  have hUg : U =ᶠ[𝓝 q] (u : Four → Four) := hsg.fun_comp u
  have hgg : g =ᶠ[𝓝 (u q)] Z.1 := htg.fun_comp Z.1
  have hφg : φ =ᶠ[𝓝 (u q)] Z.2 := htg.fun_comp Z.2
  have hcont : Tendsto (u : Four → Four) (𝓝 q) (𝓝 (u q)) :=
    (chart_differentiable hu (h.newSubset hq)).continuousAt
  have hgm : pullMetric U g =ᶠ[𝓝 q] (pullback u Z).1 := by
    filter_upwards [hUg, hUg.fderiv (𝕜 := ℝ), hcont.eventually hgg] with z hz hDz hgz
    rw [pullMetric_eq, hz, hDz, hgz]
    rfl
  have hφm : φ ∘ U =ᶠ[𝓝 q] (pullback u Z).2 := by
    exact (hUg.fun_comp φ).trans (hφg.comp_tendsto hcont)
  rw [← fieldEq_germ c hgm hφm,
    fieldEq_pullback c hU hg hφ (fun z => (hsig z).1)
      hJ (fun z => isUnit_iff_ne_zero.mpr (hsig z).2.2.ne),
    hUg.eq_of_nhds, fieldEq_germ c hgg hφg, hfield]
  simp

/-- Transport on actual regular waits, using local field covariance. -/
theorem properTransport {c : Constants} {x : Realized c} (e : QG.Canonical.Background x) :
    QG.Canonical.ProperChange.Transport e :=
  QG.Canonical.ProperChange.Transport.of_covariance fun _ _ _ _ _ _ _ _ _ h =>
    properCovariantOn h.endChange.toSmoothChange h.overlap

end QG.Scalar.Integration
