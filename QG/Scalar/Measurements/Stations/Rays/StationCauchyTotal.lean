import Mathlib.Analysis.InnerProductSpace.Dual

/-! A continuous separating pairing on a test submodule controls the Hilbert space norm. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCauchyTotal {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (Z : Submodule ℝ W)
    (hc : ∀ z, Continuous (fun v => B v z))
    (hSep : ∀ v, (∀ z ∈ Z, B v z = 0) → v = 0)
    (x : V) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ z ∈ Z, ∀ L ≥ (0:ℝ), (∀ y, |B y z| ≤ L * ‖y‖) → |B x z| ≤ A * L) :
    ‖x‖ ≤ A := by
  let F : Z →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun z => ⟨B.flip z, hc z⟩
      map_add' := fun z w => ContinuousLinearMap.ext fun v => map_add (B v) z.val w.val
      map_smul' := fun r z => ContinuousLinearMap.ext fun v => map_smul (B v) r z.val }
  let R : Z →ₗ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap.comp F
  have hEval (z : Z) (v : V) : ⟪R z, v⟫_ℝ = B v z :=
    InnerProductSpace.toDual_symm_apply
  let S := LinearMap.range R
  have hOrth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hSep v
    intro z hz
    change B v (⟨z, hz⟩ : Z).val = 0
    rw [← hEval]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self R (⟨z, hz⟩ : Z)) hv
  have hDense : DenseRange R := by
    change Dense (S : Set V)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
  have hBound : |⟪x, x⟫_ℝ| ≤ A * ‖x‖ := by
    apply hDense.induction_on (p := fun y => |⟪y, x⟫_ℝ| ≤ A * ‖y‖) x
    · exact isClosed_le (continuous_id.inner continuous_const).abs
        (continuous_const.mul continuous_norm)
    · intro z
      rw [hEval]
      apply h z z.property ‖R z‖ (norm_nonneg _)
      intro y
      rw [← hEval z]
      exact abs_real_inner_le_norm (R z) y
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hBound
  rcases eq_or_lt_of_le (norm_nonneg x) with hZero | hPos
  · rw [← hZero]
    exact hA
  · exact le_of_mul_le_mul_right hBound hPos

end QG.Scalar.Measurements.Stations
