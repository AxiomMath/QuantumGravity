import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Smoothness into a complete subspace with the inherited norm. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

private def postcomposeIsometry (I : F →ₗᵢ[ℝ] G) :
    (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) where
  toLinearMap := (ContinuousLinearMap.compL ℝ E F G I.toContinuousLinearMap).toLinearMap
  norm_map' L := by
    change ‖I.toContinuousLinearMap.comp L‖ = ‖L‖
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      change ‖I (L x)‖ ≤ _
      rw [I.norm_map]
      exact L.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      rw [← I.norm_map (L x)]
      exact (I.toContinuousLinearMap.comp L).le_opNorm x

private theorem HasFDerivAt.exists_of_isometric_comp [CompleteSpace F] (I : F →ₗᵢ[ℝ] G)
    {f : E → F} {A : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y => I (f y)) A x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ I.toContinuousLinearMap.comp L = A := by
  let S := I.toLinearMap.range
  have hclosed : IsClosed (S : Set G) := I.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : A v ∈ S := by
    have hcurve : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hline : HasDerivAt (fun t : ℝ => I (f (x + t • v))) (A v) 0 := by
      have h' : HasFDerivAt (fun y => I (f y)) A ((fun t : ℝ => x + t • v) 0) := by simpa using h
      exact h'.comp_hasDerivAt 0 hcurve
    refine hclosed.mem_of_tendsto hline.tendsto_slope_zero_right (.of_forall fun t => ?_)
    change t⁻¹ • (I (f (x + (0 + t) • v)) - I (f (x + (0 : ℝ) • v))) ∈ S
    exact S.smul_mem _ (S.sub_mem (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
  let L : E →ₗ[ℝ] F :=
    (LinearEquiv.ofInjective I.toLinearMap I.injective).symm.toLinearMap.comp (A.toLinearMap.codRestrict S hmem)
  have hL (v : E) : I (L v) = A v := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective I.toLinearMap I.injective).apply_symm_apply ⟨A v, hmem v⟩)
  let D := L.mkContinuous ‖A‖ fun v => by rw [← I.norm_map (L v), hL]; exact A.le_opNorm v
  refine ⟨D, ?_, ContinuousLinearMap.ext hL⟩
  rw [hasFDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp h hε] with y hy
  rw [← I.norm_map (f y - f x - D (y - x))]
  simpa only [map_sub, show ∀ z, I (D z) = A z from hL] using hy

/-- An isometric embedding of a Banach space detects all derivatives on
an open set. This applies in particular to closed source diagonals. -/
theorem contDiffOn_of_isometric_comp [CompleteSpace F] (I : F →ₗᵢ[ℝ] G)
    {f : E → F} {U : Set E} (hU : IsOpen U)
    (h : ContDiffOn ℝ (∞ : ℕ∞ω) (fun y => I (f y)) U) :
    ContDiffOn ℝ (∞ : ℕ∞ω) f U := by
  have aux (n : ℕ) : ∀ {F G : Type}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (I : F →ₗᵢ[ℝ] G) (f : E → F),
      ContDiffOn ℝ n (fun y => I (f y)) U → ContDiffOn ℝ n f U := by
    induction n with
    | zero =>
        intro F G _ _ _ _ _ I f h
        rw [Nat.cast_zero, contDiffOn_zero] at h ⊢
        exact I.isometry.isEmbedding.continuousOn_iff.mpr h
    | succ n ih =>
        intro F G _ _ _ _ _ I f h
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU] at h ⊢
        have hd (x : E) (hx : x ∈ U) :
            HasFDerivAt f (fderiv ℝ f x) x ∧
              I.toContinuousLinearMap.comp (fderiv ℝ f x) = fderiv ℝ (fun y => I (f y)) x := by
          obtain ⟨L, hL, he⟩ := HasFDerivAt.exists_of_isometric_comp I
            ((h.1.differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
          simpa only [hL.fderiv] using And.intro hL he
        refine ⟨fun x hx => (hd x hx).1.differentiableAt.differentiableWithinAt,
          by simp, ih (postcomposeIsometry I) _ (h.2.2.congr fun x hx => (hd x hx).2)⟩
  exact (contDiffOn_all_iff_nat.mpr fun n => aux n I f (h.of_le (by simp))) (⊤ : ℕ∞)

end QG.Scalar.Geometry.AuxiliaryPrice
