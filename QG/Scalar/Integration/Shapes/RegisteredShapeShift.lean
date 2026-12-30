import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift

/-! The isometric successor of the raw polygon columns. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Barriers.ApertureCoherentLift
  (closedSpan column closedSpanIsometry closedSpanIsometry_column closedSpanIsometry_inner_zero)

set_option autoImplicit false

/-- The consecutive Gram identity and cross-depth orthogonality give a
common linear isometry taking every prescribed column to its successor. -/
theorem exists_shift {H : Hilbert} {ι : Type} (v : ℕ → ι → H.E)
    (gram : ∀ d, Matrix.gram ℂ (v d) = Matrix.gram ℂ (v (d + 1)))
    (apart : ∀ k l : ℕ, k ≠ l → ∀ i j, ⟪v k i, v l j⟫_ℂ = 0) :
    ∃ U : Iso H H, ∀ d i, U (v d i) = v (d + 1) i := by
  let a : ℕ × ι → H.E := fun p => v p.1 p.2
  let b : ℕ × ι → H.E := fun p => v (p.1 + 1) p.2
  have joined : Matrix.gram ℂ a = Matrix.gram ℂ b := by
    ext ⟨k, i⟩ ⟨l, j⟩
    change ⟪v k i, v l j⟫_ℂ = ⟪v (k + 1) i, v (l + 1) j⟫_ℂ
    by_cases h : k = l
    · subst l
      exact congrFun (congrFun (gram k) i) j
    · rw [apart k l h i j, apart (k + 1) (l + 1) (by omega) i j]
  let K := closedSpan a
  let P := K.orthogonalProjectionOnto
  let U := closedSpanIsometry joined
  let A : H.E →ₗ[ℂ] H.E := U.toLinearMap.comp P.toLinearMap +
    (LinearMap.id - K.starProjection.toLinearMap)
  refine ⟨{ toLinearMap := A, norm_map' := ?_ }, ?_⟩
  · intro x
    let y := x - K.starProjection x
    have hy : y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hOrth : ∀ p, ⟪b p, y⟫_ℂ = 0 := fun ⟨d, i⟩ =>
      Submodule.inner_right_of_mem_orthogonal (column a (d + 1, i)).property hy
    have hIn := Submodule.inner_right_of_mem_orthogonal (P x).property hy
    have hOut := closedSpanIsometry_inner_zero joined hOrth (P x)
    have hSplit : (P x : H.E) + y = x := by
      change K.starProjection x + (x - K.starProjection x) = x
      abel
    change ‖U (P x) + y‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      _ = ‖U (P x)‖ ^ 2 + ‖y‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOut
      _ = ‖(P x : H.E)‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [U.norm_map]
        rfl
      _ = ‖(P x : H.E) + y‖ ^ 2 := by
        simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hIn).symm
      _ = _ := by rw [hSplit]
  · intro d i
    have hp : P (v d i) = column a (d, i) :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (column a (d, i))
    have hfix : K.starProjection (v d i) = v d i :=
      K.starProjection_eq_self_iff.mpr (column a (d, i)).property
    change U (P (v d i)) + (v d i - K.starProjection (v d i)) = v (d + 1) i
    rw [hp, hfix, sub_self, add_zero]
    exact closedSpanIsometry_column joined (d, i)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
