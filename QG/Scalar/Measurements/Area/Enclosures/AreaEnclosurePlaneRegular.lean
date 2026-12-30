import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePlaneSlice

/-! The compact plane-offset profiles are smooth in the original offset. -/

noncomputable section
open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Topology ContDiff

namespace QG.Scalar.Laboratory

private theorem enclosurePlane_norm_le (n : Angle) (r : ℝ) (y : enclosurePlane n) :
    ‖y‖ ≤ ‖r • n.val + (y : Space3)‖ := by
  have hy : ⟪n.val, (y : Space3)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self n.val) y.property
  have hOrth : ⟪r • n.val, (y : Space3)⟫_ℝ = 0 := by simp [real_inner_smul_left, hy]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pow_two, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real hOrth]
  exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Offset differentiation is the Cartesian derivative in the normal
direction. Outside the fixed tangential ball every differentiated
integrand is zero, so the same plane measure works at every offset. -/
theorem enclosurePlaneProfile_hasDerivAt (n : Angle) (b s : ℝ) {a : ℝ} {f : Function3}
    (hf : ContDiff ℝ 1 f) (hSupp : tsupport f ⊆ closedBall (0 : Space3) a) :
    HasDerivAt (enclosurePlaneProfile n b f)
      (enclosurePlaneProfile n b (fun x => fderiv ℝ f x n.val) s) s := by
  let K := closedBall (0 : enclosurePlane n) a
  let G (r : ℝ) (y : enclosurePlane n) := (r-b) • n.val + (y : Space3)
  let D (x : Space3) : ℝ := fderiv ℝ f x n.val
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDS : tsupport D ⊆ closedBall (0 : Space3) a :=
    (tsupport_fderiv_apply_subset ℝ n.val).trans hSupp
  have hOff (r : ℝ) (y : enclosurePlane n) (hy : y ∉ K) : G r y ∉ closedBall 0 a := by
    intro hx
    apply hy
    have hNorm : ‖G r y‖ ≤ a := by simpa [mem_closedBall, dist_zero_right] using hx
    exact mem_closedBall_zero_iff.mpr ((enclosurePlane_norm_le n (r-b) y).trans hNorm)
  have hF (r : ℝ) : Continuous (fun y => f (G r y)) :=
    hf.continuous.comp (continuous_const.add continuous_subtype_val)
  have hFcompact (r : ℝ) : HasCompactSupport (fun y => f (G r y)) := by
    refine (isCompact_closedBall (0 : enclosurePlane n) a).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_closedBall)
    intro y hy
    by_contra h
    exact hy (image_eq_zero_of_notMem_tsupport fun hs => hOff r y h (hSupp hs))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space3) a).exists_bound_of_continuousOn hD.continuousOn
  have hDominates (y : enclosurePlane n) (r : ℝ) : ‖D (G r y)‖ ≤ K.indicator (fun _ => max 0 B) y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      by_cases hx : G r y ∈ closedBall 0 a
      · exact (hB _ hx).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hDS hs)), norm_zero]
        exact le_max_left _ _
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport (fun hs => hOff r y hy (hDS hs)), norm_zero]
  have hBound : Integrable (K.indicator (fun _ => max 0 B)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hDiff (y : enclosurePlane n) (r : ℝ) : HasDerivAt (fun q => f (G q y)) (D (G r y)) r := by
    have hLine : HasDerivAt (fun q => G q y) n.val r := by
      simpa only [G, one_smul] using (((hasDerivAt_id' r).sub_const b).smul_const n.val).add_const (y : Space3)
    exact (hf.differentiable one_ne_zero (G r y)).hasFDerivAt.comp_hasDerivAt r hLine
  have hMean := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := univ) (F := fun r y => f (G r y)) (F' := fun r y => D (G r y))
    univ_mem (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hF s).integrable_of_hasCompactSupport (hFcompact s))
    (hD.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
    (Eventually.of_forall fun y r _ => hDominates y r) hBound
    (Eventually.of_forall fun y r _ => hDiff y r)).2
  exact hMean.const_mul ((2*Real.pi)⁻¹)

/-- Every compact smooth Cartesian test has a compact smooth plane-offset
profile, without discarding any signed frequencies or angular directions. -/
theorem enclosurePlaneProfile_smooth (n : Angle) (b : ℝ) {a : ℝ} {f : Function3}
    (hf : ContDiff ℝ ∞ f) (hSupp : tsupport f ⊆ closedBall (0 : Space3) a) :
    ContDiff ℝ ∞ (enclosurePlaneProfile n b f) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing f with
  | zero =>
      refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => ?_)
      exact (enclosurePlaneProfile_hasDerivAt n b s (hf.of_le (by simp)) hSupp).continuousAt
  | succ m ih =>
      let D (x : Space3) : ℝ := fderiv ℝ f x n.val
      have hD : ContDiff ℝ ∞ D := (hf.fderiv_right (by simp)).clm_apply contDiff_const
      have hDS : tsupport D ⊆ closedBall (0 : Space3) a :=
        (tsupport_fderiv_apply_subset ℝ n.val).trans hSupp
      have hDer (s : ℝ) := enclosurePlaneProfile_hasDerivAt n b s (hf.of_le (by simp)) hSupp
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hDer s).differentiableAt, by simp, ?_⟩
      have hEq : deriv (enclosurePlaneProfile n b f) = enclosurePlaneProfile n b D :=
        funext fun s => (hDer s).deriv
      rw [hEq]
      exact ih hD hDS

end QG.Scalar.Laboratory
