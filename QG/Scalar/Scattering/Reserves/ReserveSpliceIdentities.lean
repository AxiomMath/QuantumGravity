import QG.Scalar.Scattering.Reserves.ReserveSplice

/-! Initial and final projections of the two-step reserve splice. -/

noncomputable section
open Set TopologicalSpace
open scoped Classical

namespace QG.Scalar.Scattering

variable {𝕜 : Type*} [RCLike 𝕜]
namespace ReserveSpliceData

open private partial_mul_initial adjoint_mul_eq_zero_of_orthogonal_final
  mul_adjoint_eq_zero_of_orthogonal_initial from QG.Scalar.Scattering.Reserves.ReserveSplice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [SeparableSpace H] (D : ReserveSpliceData 𝕜 H)

private theorem firstStage_source :
    D.firstStage * (D.trial - D.reserve) = D.firstStage :=
  partial_mul_initial (D.reserve_proj.sub_of_mul_eq_right D.trial_proj D.trial_reserve) D.firstStage_initial

private theorem firstStage_final :
    (D.firstStage * D.firstStage.adjoint) * D.firstStage = D.firstStage := by
  rw [mul_assoc, D.firstStage_initial, D.firstStage_source]

private theorem finalDefect_firstStage : D.finalDefect * D.firstStage = 0 := by
  rw [finalDefect, sub_mul, D.firstStage_target, D.firstStage_final, sub_self]

private theorem secondMap_target : D.finalDefect * D.secondMap = D.secondMap := by
  have h := partial_mul_initial (S := D.secondMap.adjoint) D.finalDefect_proj
    (by rw [ContinuousLinearMap.adjoint_adjoint, D.secondMap_final])
  change star D.secondMap * D.finalDefect = star D.secondMap at h
  simpa only [star_mul, D.finalDefect_proj.isSelfAdjoint.star_eq, star_star] using congrArg star h

private theorem secondMap_source : D.secondMap * D.reserve = D.secondMap :=
  partial_mul_initial D.reserve_proj D.secondMap_initial

private theorem secondMap_firstSource : D.secondMap * (D.trial - D.reserve) = 0 := by
  have h : D.reserve * D.trial = D.reserve := by
    simpa [star_mul, D.reserve_proj.isSelfAdjoint.star_eq, D.trial_proj.isSelfAdjoint.star_eq] using
      congrArg star D.trial_reserve
  calc
    D.secondMap * (D.trial - D.reserve) =
        (D.secondMap * D.reserve) * (D.trial - D.reserve) :=
      congrArg (· * (D.trial - D.reserve)) D.secondMap_source.symm
    _ = 0 := by rw [mul_assoc, mul_sub, h, D.reserve_proj.isIdempotentElem.eq, sub_self, mul_zero]

/-- The cell splice is isometric on the entire trial range. -/
theorem splice_initial : D.splice.adjoint * D.splice = D.trial := by
  have h₀ := adjoint_mul_eq_zero_of_orthogonal_final D.finalDefect_proj
    D.secondMap_target D.finalDefect_firstStage
  have h₁ : D.firstStage.adjoint * D.secondMap = 0 := by
    change star D.secondMap * D.firstStage = 0 at h₀
    change star D.firstStage * D.secondMap = 0
    simpa only [star_mul, star_star, star_zero] using congrArg star h₀
  simp only [splice, map_add ContinuousLinearMap.adjoint, add_mul, mul_add,
    D.firstStage_initial, D.secondMap_initial, h₀, h₁, zero_add, add_zero, sub_add_cancel]

/-- The cell splice is onto the target range. -/
theorem splice_final : D.splice * D.splice.adjoint = D.target := by
  have h₀ := mul_adjoint_eq_zero_of_orthogonal_initial
    (D.reserve_proj.sub_of_mul_eq_right D.trial_proj D.trial_reserve)
    D.firstStage_source D.secondMap_firstSource
  have h₁ : D.secondMap * D.firstStage.adjoint = 0 := by
    change D.firstStage * star D.secondMap = 0 at h₀
    change D.secondMap * star D.firstStage = 0
    simpa only [star_mul, star_star, star_zero] using congrArg star h₀
  simp only [splice, map_add ContinuousLinearMap.adjoint, add_mul, mul_add, h₀, h₁, zero_add, add_zero,
    D.secondMap_final, finalDefect]
  abel

/-- The two reserve maps leave the original overlap polar unchanged. -/
theorem splice_retained : D.splice * D.retained = D.polar := by
  have hr : D.reserve * D.retained = 0 := by
    simpa [star_mul, D.reserve_proj.isSelfAdjoint.star_eq, D.retained_proj.isSelfAdjoint.star_eq] using
      congrArg star D.retained_reserve
  have h₁ : D.firstMap * D.retained = 0 := by
    have h := partial_mul_initial D.initialDefect_proj D.firstMap_initial
    calc
      _ = (D.firstMap * D.initialDefect) * D.retained := congrArg (· * D.retained) h.symm
      _ = _ := by
        rw [mul_assoc, initialDefect, sub_mul, sub_mul, D.trial_retained, hr,
          D.retained_proj.isIdempotentElem.eq, sub_zero, sub_self, mul_zero]
  have h₂ : D.secondMap * D.retained = 0 := by
    calc
      _ = (D.secondMap * D.reserve) * D.retained := congrArg (· * D.retained) D.secondMap_source.symm
      _ = _ := by rw [mul_assoc, hr, mul_zero]
  rw [splice, firstStage, add_mul, add_mul, h₁, h₂, add_zero, add_zero,
    partial_mul_initial D.retained_proj D.polar_initial]

/-- The incoming reserve is sent onto the final defect by the second map. -/
theorem splice_reserve : D.splice * D.reserve = D.secondMap := by
  have hz : D.firstStage * D.reserve = 0 := by
    calc
      _ = (D.firstStage * (D.trial - D.reserve)) * D.reserve :=
        congrArg (· * D.reserve) D.firstStage_source.symm
      _ = 0 := by rw [mul_assoc, sub_mul, D.trial_reserve,
        D.reserve_proj.isIdempotentElem.eq, sub_self, mul_zero]
  rw [splice, add_mul, hz, zero_add, D.secondMap_source]

/-- The part of the trial range orthogonal to both the retained space and
the incoming reserve is sent precisely by the first map. -/
theorem splice_initialDefect : D.splice * D.initialDefect = D.firstMap := by
  have hi : D.splice * D.trial = D.splice :=
    partial_mul_initial D.trial_proj D.splice_initial
  rw [initialDefect, mul_sub, mul_sub, hi, D.splice_reserve, D.splice_retained, splice, firstStage]
  abel

/-- The initial defect maps into the closed span of the chosen first
sequence, hence into the physical first half whenever those columns
belong to that closed subspace. -/
theorem splice_initialDefect_range :
    (D.splice * D.initialDefect).range ≤
      (Submodule.span 𝕜 (Set.range D.first)).topologicalClosure := by
  rw [D.splice_initialDefect, firstMap]
  exact hilbertPaddedColumnMap_range_le _ _ (Submodule.isClosed_topologicalClosure _)
    (fun i => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))

end ReserveSpliceData
end QG.Scalar.Scattering
