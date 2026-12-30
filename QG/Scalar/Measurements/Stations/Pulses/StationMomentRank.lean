import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Isomorphisms

/-! Finite-rank approximation from a bound on the common moment kernel. -/

noncomputable section

open Set Submodule

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- If the error bound holds on synthesized vectors with zero moments, then
the orthogonal complement of their closed span carries all but that error
and has dimension at most the number of independent moment coordinates. -/
theorem stationMomentRank_of_kernel
    {X E F G : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (H : X →ₗ[ℝ] E) (hH : DenseRange H) (M : X →ₗ[ℝ] G)
    (T : E →L[ℝ] F) {δ : ℝ} (hδ : 0 ≤ δ)
    (hKernel : ∀ x, M x = 0 → ‖T (H x)‖ ≤ δ * ‖H x‖) :
    ∃ A : E →L[ℝ] F, FiniteDimensional ℝ A.toLinearMap.range ∧
      Module.finrank ℝ A.toLinearMap.range ≤ Module.finrank ℝ G ∧ ‖T - A‖ ≤ δ := by
  let N := M.ker.map H
  let U := N.topologicalClosure
  let : CompleteSpace U := N.isClosed_topologicalClosure.completeSpace_coe
  have hSmall (y : E) (hy : y ∈ U) : ‖T y‖ ≤ δ * ‖y‖ := by
    have hClosed : IsClosed {v : E | ‖T v‖ ≤ δ * ‖v‖} :=
      isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
    apply closure_minimal _ hClosed (show y ∈ closure (N : Set E) from hy)
    rintro v ⟨x, hx, rfl⟩
    exact hKernel x (LinearMap.mem_ker.mp hx)
  let Q := Uᗮ.orthogonalProjectionOnto
  let R : X →ₗ[ℝ] Uᗮ := Q.toLinearMap.comp H
  have hKer : M.ker ≤ R.ker := by
    intro x hx
    have hxU : H x ∈ U := N.le_topologicalClosure (mem_map_of_mem hx)
    exact LinearMap.mem_ker.mpr (U.orthogonalProjectionOnto_orthogonal_apply_eq_zero hxU)
  let L := M.ker.liftQ R hKer
  let : FiniteDimensional ℝ (X ⧸ M.ker) := M.quotKerEquivRange.symm.finiteDimensional
  have hRange : L.range = R.range := by
    rw [← LinearMap.range_comp_of_range_eq_top L M.ker.range_mkQ]
    exact congrArg LinearMap.range (M.ker.liftQ_mkQ R hKer)
  let : FiniteDimensional ℝ R.range :=
    hRange ▸ (inferInstance : FiniteDimensional ℝ L.range)
  have hQ : Function.Surjective Q := fun y =>
    ⟨y, Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hDense : DenseRange R := hQ.denseRange.comp hH Q.continuous
  have hTop : R.range = ⊤ := by
    apply top_unique
    intro y _
    exact R.range.closed_of_finiteDimensional.closure_subset (hDense y)
  have hL : Function.Surjective L := LinearMap.range_eq_top.mp (hRange.trans hTop)
  let : FiniteDimensional ℝ Uᗮ := FiniteDimensional.of_surjective L hL
  have hDim : Module.finrank ℝ Uᗮ ≤ Module.finrank ℝ G :=
    (LinearMap.finrank_le_finrank_of_surjective hL).trans
      (M.quotKerEquivRange.finrank_eq.le.trans (Submodule.finrank_le M.range))
  let Tperp := T.comp Uᗮ.subtypeL
  let A := Tperp.comp Q
  have hA : A.toLinearMap.range = Tperp.toLinearMap.range :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hQ)
  refine ⟨A, hA.symm ▸ inferInstance, hA.symm ▸ ?_, (T - A).opNorm_le_bound hδ ?_⟩
  · exact Tperp.toLinearMap.finrank_range_le.trans hDim
  · intro y
    have hErr : (T - A) y = T (U.starProjection y) := by
      change T y - T (Uᗮ.starProjection y) = _
      rw [← map_sub]
      exact congrArg T (sub_eq_iff_eq_add.mpr
        (U.starProjection_add_starProjection_orthogonal y).symm)
    rw [hErr]
    exact (hSmall _ (U.starProjection_apply_mem y)).trans
      (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le y) hδ)

end QG.Scalar.Measurements.Stations
