import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A local proper rotation for simultaneous transport of the two rest axes and spin slots
in the narrow quartic. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel QG.Scalar.Binding

private def lateAxisReflect (u : Space3) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (ℝ ∙ u)ᗮ.reflection

private theorem lateAxisReflect_det {u : Space3} (hu : u ≠ 0) :
    LinearMap.det (lateAxisReflect u).toLinearMap = -1 := by
  rw [lateAxisReflect, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hu]
  norm_num

private def lateAxisRotation (b : Space3) (hb : b ≠ 0) (v : Space3) : VacancyRotation :=
  if hv : v + b = 0 then
    ⟨LinearIsometryEquiv.refl ℝ Space3, LinearMap.det_id⟩
  else
    ⟨(lateAxisReflect b).trans (lateAxisReflect (v + b)), by
      change LinearMap.det ((lateAxisReflect (v + b)).toLinearMap.comp
        (lateAxisReflect b).toLinearMap) = 1
      rw [LinearMap.det_comp, lateAxisReflect_det hv, lateAxisReflect_det hb]
      norm_num⟩

private theorem lateAxisRotation_apply {b v : Space3} (hb : b ≠ 0) (hv : v + b ≠ 0)
    (k : Space3) :
    (lateAxisRotation b hb v).val k = lateAxisReflect (v + b) (lateAxisReflect b k) := by
  simp only [lateAxisRotation, dite_eq_right hv, LinearIsometryEquiv.trans_apply]

private theorem lateAxisRotation_symm_apply {b v : Space3} (hb : b ≠ 0)
    (hv : v + b ≠ 0) (k : Space3) :
    (lateAxisRotation b hb v).val.symm k = lateAxisReflect b (lateAxisReflect (v + b) k) := by
  rw [lateAxisRotation, dite_eq_right hv]
  change (lateAxisReflect b).symm ((lateAxisReflect (v + b)).symm k) = _
  simp only [lateAxisReflect, Submodule.reflection_symm]

private def lateAxisReflectFormula (p : Space3 × Space3) : Space3 :=
  p.2 - (2 * (⟪p.1, p.2⟫_ℝ / ⟪p.1, p.1⟫_ℝ)) • p.1

private theorem lateAxisReflect_eq_formula (u k : Space3) :
    lateAxisReflect u k = lateAxisReflectFormula (u, k) := by
  rw [lateAxisReflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [lateAxisReflectFormula, real_inner_self_eq_norm_sq, neg_sub]
  rw [two_nsmul, ← add_smul, ← two_mul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

private theorem lateAxisReflectFormula_smooth {p : Space3 × Space3} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ 1 lateAxisReflectFormula p := by
  have h₁ : ContDiffAt ℝ 1 (fun q : Space3 × Space3 => q.1) p := by fun_prop
  have h₂ : ContDiffAt ℝ 1 (fun q : Space3 × Space3 => q.2) p := by fun_prop
  have hden : ⟪p.1, p.1⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hp).ne'
  exact h₂.sub ((contDiffAt_const.mul ((h₁.inner ℝ h₂).div (h₁.inner ℝ h₁) hden)).smul h₁)

private theorem lateAxisReflect_partial_bound :
    ∃ C ≥ (0 : ℝ), ∀ (b v k : Space3), 1 ≤ ‖v + b‖ → ‖v + b‖ ≤ 3 → ‖k‖ ≤ 1 →
      ContDiffAt ℝ 1 (fun y => lateAxisReflect (y + b) k) v ∧
      ‖fderiv ℝ (fun y => lateAxisReflect (y + b) k) v‖ ≤ C := by
  let U : Set (Space3 × Space3) := {p | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hSmooth : ContDiffOn ℝ 1 lateAxisReflectFormula U :=
    fun _ hp => (lateAxisReflectFormula_smooth hp).contDiffWithinAt
  -- The annulus keeps the denominator uniformly away from zero.
  let K : Set (Space3 × Space3) := {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 1}
  have hClosed : IsClosed K :=
    (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.norm continuous_const))
  have hCompact : IsCompact K := by
    refine (isCompact_closedBall (0 : Space3 × Space3) 3).of_isClosed_subset hClosed ?_
    rintro p ⟨_, hp, hk⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hp (hk.trans (by norm_num))
  have hKU : K ⊆ U := by
    rintro p ⟨hp, _, _⟩ he
    simp only [he, norm_zero] at hp
    norm_num at hp
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn
    ((hSmooth.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  refine ⟨max 0 M, le_max_left _ _, fun b v k hlow hhigh hk => ?_⟩
  have hp : (v + b, k) ∈ K := ⟨hlow, hhigh, hk⟩
  let I := ContinuousLinearMap.inl ℝ Space3 Space3
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [I, Prod.norm_def]
  have hSlice : HasFDerivAt (fun y => (y + b, k)) I v :=
    ((hasFDerivAt_id v).add_const b).prodMk (hasFDerivAt_const k v)
  have hSliceSmooth : ContDiffAt ℝ 1 (fun y => (y + b, k)) v := by fun_prop
  have hAt : ContDiffAt ℝ 1 lateAxisReflectFormula (v + b, k) :=
    lateAxisReflectFormula_smooth (hKU hp)
  have hEq : (fun y => lateAxisReflect (y + b) k) =
      lateAxisReflectFormula ∘ (fun y => (y + b, k)) :=
    funext fun y => lateAxisReflect_eq_formula (y + b) k
  rw [hEq]
  refine ⟨hAt.comp v hSliceSmooth, ?_⟩
  rw [((hAt.differentiableAt one_ne_zero).hasFDerivAt.comp v hSlice).fderiv]
  calc
    _ ≤ ‖fderiv ℝ lateAxisReflectFormula (v + b, k)‖ * ‖I‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ lateAxisReflectFormula (v + b, k)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hI
    _ ≤ max 0 M := (hM _ hp).trans (le_max_right _ _)

/-- One uniform first-derivative bound works for the proper rotation and its inverse
on the unit ball of test vectors over every half-radius ball about a unit axis. -/
theorem late_axis_rotation :
    ∃ C ≥ (0 : ℝ), ∀ b : Space3, ‖b‖ = 1 →
      ∃ R : Space3 → VacancyRotation, ∀ v : Space3, ‖v - b‖ < 1 / 2 →
        (‖v‖ = 1 → (R v).val b = v) ∧
        ∀ k : Space3, ‖k‖ ≤ 1 →
          ContDiffAt ℝ 1 (fun y => (R y).val k) v ∧
          ContDiffAt ℝ 1 (fun y => (R y).val.symm k) v ∧
          ‖fderiv ℝ (fun y => (R y).val k) v‖ ≤ C ∧
          ‖fderiv ℝ (fun y => (R y).val.symm k) v‖ ≤ C := by
  obtain ⟨C, hC, hPartial⟩ := lateAxisReflect_partial_bound
  refine ⟨C, hC, fun b hb => ?_⟩
  have hb₀ : b ≠ 0 := by
    intro he
    simp [he] at hb
  refine ⟨lateAxisRotation b hb₀, fun v hv => ?_⟩
  have htwo : ‖(2 : ℝ) • b‖ = 2 := by rw [norm_smul, hb]; norm_num
  have hdiff : (v + b) - (v - b) = (2 : ℝ) • b := by module
  have hsum : (v - b) + (2 : ℝ) • b = v + b := by module
  have hlow : 1 ≤ ‖v + b‖ := by
    have h := norm_sub_le (v + b) (v - b)
    rw [hdiff, htwo] at h
    linarith
  have hhigh : ‖v + b‖ ≤ 3 := by
    have h := norm_add_le (v - b) ((2 : ℝ) • b)
    rw [hsum, htwo] at h
    linarith
  have hv₀ : v + b ≠ 0 := by
    intro he
    simp only [he, norm_zero] at hlow
    norm_num at hlow
  constructor
  · intro hvUnit
    have h : lateAxisReflect (v + b) b = -v := by
      unfold lateAxisReflect
      rw [add_comm]
      simpa only [sub_neg_eq_add] using
        (Submodule.reflection_sub (v := b) (w := -v) (by rw [norm_neg, hb, hvUnit]))
    rw [lateAxisRotation_apply hb₀ hv₀]
    have hself : lateAxisReflect b b = -b :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg b
    rw [hself, map_neg, h, neg_neg]
  · intro k hk
    -- The fixed reflection acts before the moving one in the forward direction
    -- and after it in the inverse direction.
    let A : Space3 →L[ℝ] Space3 := (lateAxisReflect b).toLinearIsometry.toContinuousLinearMap
    have hA : ‖A‖ ≤ 1 := (lateAxisReflect b).toLinearIsometry.norm_toContinuousLinearMap_le
    have hNear : ∀ᶠ y : Space3 in 𝓝 v, y + b ≠ 0 :=
      (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const).mem_nhds hv₀
    have hFor : (fun y => (lateAxisRotation b hb₀ y).val k) =ᶠ[𝓝 v]
        (fun y => lateAxisReflect (y + b) (lateAxisReflect b k)) :=
      hNear.mono fun _ hy => lateAxisRotation_apply hb₀ hy k
    have hInv : (fun y => (lateAxisRotation b hb₀ y).val.symm k) =ᶠ[𝓝 v]
        (A ∘ fun y => lateAxisReflect (y + b) k) :=
      hNear.mono fun _ hy => lateAxisRotation_symm_apply hb₀ hy k
    have hAk : ‖lateAxisReflect b k‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hk
    obtain ⟨hForSmooth, hForBound⟩ := hPartial b v (lateAxisReflect b k) hlow hhigh hAk
    obtain ⟨hInvSmooth, hInvBound⟩ := hPartial b v k hlow hhigh hk
    refine ⟨hForSmooth.congr_of_eventuallyEq hFor,
      (A.contDiff.contDiffAt.comp v hInvSmooth).congr_of_eventuallyEq hInv,
      ?_, ?_⟩
    · rwa [hFor.fderiv_eq]
    · rw [hInv.fderiv_eq,
        (A.hasFDerivAt.comp v (hInvSmooth.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
      calc
        _ ≤ ‖A‖ * ‖fderiv ℝ (fun y => lateAxisReflect (y + b) k) v‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (fun y => lateAxisReflect (y + b) k) v‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hA
        _ ≤ C := hInvBound

end QG.Scalar.Scattering
