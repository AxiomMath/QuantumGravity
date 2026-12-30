import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Compactness of the Hilbert adjoint for relative rows. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false

/-- The Hilbert adjoint of a compact operator is compact. -/
theorem groupCompact_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (hT : IsCompactOperator T) : IsCompactOperator T.adjoint := by
  let S := T.comp T.adjoint
  let B := Metric.closedBall (0 : F) 1
  have hS : IsCompactOperator S := hT.comp_clm T.adjoint
  have hTotal : TotallyBounded (S '' B) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.adjoint.toLinearMap
    (by norm_num : 0 < (1 : ℝ))).mpr
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  rw [totallyBounded_closure]
  change TotallyBounded (T.adjoint '' B)
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN, hFinite, hCover⟩ :=
    Metric.finite_approx_of_totallyBounded hTotal (ε^2 / 2) (by positivity)
  let : Finite N := hFinite
  choose v hvB hv using fun z : N => hN z.property
  refine ⟨range (fun z : N => T.adjoint (v z)), finite_range _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨z, hz, hNear⟩ := mem_iUnion₂.mp (hCover (mem_image_of_mem S hu))
  let y := v ⟨z, hz⟩
  refine mem_iUnion₂.mpr ⟨T.adjoint y, ⟨⟨z, hz⟩, rfl⟩, ?_⟩
  have hClose : ‖S (u - y)‖ < ε^2 / 2 := by
    rw [map_sub, show S y = z from hv ⟨z, hz⟩, ← dist_eq_norm]
    exact hNear
  have hDistance : ‖u - y‖ ≤ 2 := by
    have hy : y ∈ B := hvB ⟨z, hz⟩
    change u ∈ Metric.closedBall 0 1 at hu
    change y ∈ Metric.closedBall 0 1 at hy
    rw [Metric.mem_closedBall, dist_zero_right] at hu hy
    exact (norm_sub_le u y).trans ((add_le_add hu hy).trans_eq (by norm_num))
  have hSquare : ‖T.adjoint (u - y)‖^2 ≤ ‖u - y‖ * ‖S (u - y)‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), T.adjoint_inner_left]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  calc
    _ ≤ ‖u - y‖ * ‖S (u - y)‖ := hSquare
    _ ≤ 2 * ‖S (u - y)‖ := mul_le_mul_of_nonneg_right hDistance (norm_nonneg _)
    _ < ε^2 := by rwa [mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]

end QG.Scalar.Integration.RegisteredSplitting
