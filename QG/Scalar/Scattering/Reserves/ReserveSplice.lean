import QG.Scalar.Scattering.Reserves.HilbertColumnMap

/-! The two reserve replacements in an axial multiplicity space. -/

noncomputable section
open Set InnerProductSpace TopologicalSpace
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private abbrev SpliceOp (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] := H →L[𝕜] H

private theorem projection_closed_range {P : SpliceOp 𝕜 H} (hP : IsStarProjection P) :
    IsClosed (P.range : Set H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem

private theorem mul_starProjection_of_range_le (S P : SpliceOp 𝕜 H) (hP : IsStarProjection P)
    (h : S.range ≤ P.range) : P * S = S := by
  ext x
  have hx : S x ∈ P.range := h ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  change P (S x) = S x
  rw [← hy]
  exact DFunLike.congr_fun hP.isIdempotentElem.eq y

private theorem partial_mul_initial {S P : SpliceOp 𝕜 H} (hP : IsStarProjection P)
    (h : S.adjoint * S = P) : S * P = S := by
  ext x
  have he : x - P x ∈ (S.adjoint ∘L S).ker := by
    rw [show S.adjoint ∘L S = P from h]
    change P (x - P x) = 0
    rw [map_sub, show P (P x) = P x from DFunLike.congr_fun hP.isIdempotentElem.eq x, sub_self]
  rw [ContinuousLinearMap.ker_adjoint_comp_self] at he
  change S (x - P x) = 0 at he
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

private theorem partial_final_projection {S P : SpliceOp 𝕜 H} (hP : IsStarProjection P)
    (h : S.adjoint * S = P) : IsStarProjection (S * S.adjoint) := by
  refine ⟨?_, ?_⟩
  · change (S * S.adjoint) * (S * S.adjoint) = S * S.adjoint
    calc
      _ = (S * (S.adjoint * S)) * S.adjoint := by noncomm_ring
      _ = _ := by rw [h, partial_mul_initial hP h]
  · change star (S * star S) = S * star S
    rw [star_mul, star_star]

private theorem adjoint_mul_eq_zero_of_orthogonal_final {S T P : SpliceOp 𝕜 H}
    (hP : IsStarProjection P) (hS : P * S = S) (hT : P * T = 0) : S.adjoint * T = 0 := by
  have hs : S.adjoint * P = S.adjoint := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint, star_zero] using congrArg star hS
  rw [← hs, mul_assoc, hT, mul_zero]

private theorem mul_adjoint_eq_zero_of_orthogonal_initial {S T P : SpliceOp 𝕜 H}
    (hP : IsStarProjection P) (hS : S * P = S) (hT : T * P = 0) : S * T.adjoint = 0 := by
  have ht : P * T.adjoint = 0 := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint, star_zero] using congrArg star hT
  rw [← hS, mul_assoc, ht, mul_zero]

/-- The physical inputs required in one weight and parity. The two reserve
sequences lie in the same reserve projection, in mutually orthogonal halves. -/
structure ReserveSpliceData (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  trial : SpliceOp 𝕜 H
  target : SpliceOp 𝕜 H
  reserve : SpliceOp 𝕜 H
  retained : SpliceOp 𝕜 H
  polar : SpliceOp 𝕜 H
  trial_proj : IsStarProjection trial
  target_proj : IsStarProjection target
  reserve_proj : IsStarProjection reserve
  retained_proj : IsStarProjection retained
  trial_reserve : trial * reserve = reserve
  trial_retained : trial * retained = retained
  target_reserve : target * reserve = reserve
  retained_reserve : retained * reserve = 0
  polar_initial : polar.adjoint * polar = retained
  polar_target : target * polar = polar
  polar_reserve : reserve * polar = 0
  first : ℕ → H
  second : ℕ → H
  first_orthonormal : Orthonormal 𝕜 first
  second_orthonormal : Orthonormal 𝕜 second
  first_reserve : ∀ i, reserve (first i) = first i
  second_reserve : ∀ i, reserve (second i) = second i
  first_second : ∀ i j, ⟪first i, second j⟫_𝕜 = 0

namespace ReserveSpliceData

variable (D : ReserveSpliceData 𝕜 H)

def initialDefect : SpliceOp 𝕜 H := D.trial - D.reserve - D.retained

theorem initialDefect_proj : IsStarProjection D.initialDefect := by
  have hz : D.reserve * D.retained = 0 := by
    simpa [star_mul, D.retained_proj.isSelfAdjoint.star_eq, D.reserve_proj.isSelfAdjoint.star_eq]
      using congrArg star D.retained_reserve
  apply D.retained_proj.sub_of_mul_eq_right (D.reserve_proj.sub_of_mul_eq_right D.trial_proj D.trial_reserve)
  rw [sub_mul, D.trial_retained, hz, sub_zero]

variable [SeparableSpace H]

private theorem projectedColumn_projection {P : SpliceOp 𝕜 H} (hP : IsStarProjection P) :
    (Submodule.span 𝕜 (Set.range (projectedHilbertColumn P))).topologicalClosure.starProjection = P := by
  refine ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection hP ?_
  rw [Submodule.range_starProjection, projectedHilbertColumn_closedSpan P (projection_closed_range hP)]

/-- Send the whole remaining initial defect into the first reserve half. -/
def firstMap : SpliceOp 𝕜 H :=
  hilbertPaddedColumnMap (projectedHilbertColumn_orthonormal D.initialDefect) D.first_orthonormal

theorem firstMap_initial : D.firstMap.adjoint * D.firstMap = D.initialDefect := by
  rw [firstMap, hilbertPaddedColumnMap_initial, projectedColumn_projection D.initialDefect_proj]

theorem firstMap_reserve : D.reserve * D.firstMap = D.firstMap := by
  apply mul_starProjection_of_range_le _ _ D.reserve_proj
  exact hilbertPaddedColumnMap_range_le _ _ (projection_closed_range D.reserve_proj)
    (fun i => ⟨D.first i, D.first_reserve i⟩)

theorem firstMap_adjoint_unused (j : ℕ) : D.firstMap.adjoint (D.second j) = 0 := by
  simp only [firstMap, hilbertPaddedColumnMap_adjoint_apply, D.first_second, zero_smul, tsum_zero]

def firstStage : SpliceOp 𝕜 H := D.polar + D.firstMap

theorem firstStage_initial : D.firstStage.adjoint * D.firstStage = D.trial - D.reserve := by
  have h₀ := adjoint_mul_eq_zero_of_orthogonal_final D.reserve_proj D.firstMap_reserve D.polar_reserve
  have h₁ : D.polar.adjoint * D.firstMap = 0 := by
    simpa only [star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, star_zero]
      using congrArg star h₀
  simp only [firstStage, map_add ContinuousLinearMap.adjoint, add_mul, mul_add,
    D.polar_initial, D.firstMap_initial, h₀, h₁, zero_add, add_zero, initialDefect]
  abel

theorem firstStage_target : D.target * D.firstStage = D.firstStage := by
  rw [firstStage, mul_add, D.polar_target]
  congr 1
  calc
    D.target * D.firstMap = D.target * (D.reserve * D.firstMap) :=
      congrArg (D.target * ·) D.firstMap_reserve.symm
    _ = D.firstMap := by rw [← mul_assoc, D.target_reserve, D.firstMap_reserve]

private theorem firstStage_proj : IsStarProjection (D.firstStage * D.firstStage.adjoint) :=
  partial_final_projection (D.reserve_proj.sub_of_mul_eq_right D.trial_proj D.trial_reserve)
    D.firstStage_initial

/-- The complement in the target after both retained and first-half images. -/
def finalDefect : SpliceOp 𝕜 H := D.target - D.firstStage * D.firstStage.adjoint

theorem finalDefect_proj : IsStarProjection D.finalDefect :=
  D.firstStage_proj.sub_of_mul_eq_right D.target_proj (by rw [← mul_assoc, D.firstStage_target])

theorem finalDefect_unused (j : ℕ) : D.finalDefect (D.second j) = D.second j := by
  have h : D.polar.adjoint * D.reserve = 0 := by
    simpa only [star_mul, D.reserve_proj.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint, star_zero] using congrArg star D.polar_reserve
  have hz : D.polar.adjoint (D.second j) = 0 := by
    have hz := DFunLike.congr_fun h (D.second j)
    change D.polar.adjoint (D.reserve (D.second j)) = 0 at hz
    rwa [D.second_reserve] at hz
  have ht : D.target (D.second j) = D.second j := by
    have ht := DFunLike.congr_fun D.target_reserve (D.second j)
    change D.target (D.reserve (D.second j)) = D.reserve (D.second j) at ht
    rwa [D.second_reserve] at ht
  simp [finalDefect, firstStage, ht, hz, D.firstMap_adjoint_unused]

theorem reserve_basis_orthonormal : Orthonormal 𝕜 (projectedHilbertColumn D.reserve) :=
  projectedHilbertColumn_full_orthonormal _ (projection_closed_range D.reserve_proj)
    D.second_orthonormal (fun i => ⟨D.second i, D.second_reserve i⟩)

theorem finalDefect_basis_orthonormal : Orthonormal 𝕜 (projectedHilbertColumn D.finalDefect) :=
  projectedHilbertColumn_full_orthonormal _ (projection_closed_range D.finalDefect_proj)
    D.second_orthonormal (fun i => ⟨D.second i, D.finalDefect_unused i⟩)

/-- Send the full reserve onto the final complement. Both bases are
infinite by the second-half witness. -/
def secondMap : SpliceOp 𝕜 H :=
  hilbertColumnMap D.reserve_basis_orthonormal D.finalDefect_basis_orthonormal

theorem secondMap_initial : D.secondMap.adjoint * D.secondMap = D.reserve := by
  rw [secondMap, hilbertColumnMap_initial, projectedColumn_projection D.reserve_proj]

theorem secondMap_final : D.secondMap * D.secondMap.adjoint = D.finalDefect := by
  rw [secondMap, hilbertColumnMap_final, projectedColumn_projection D.finalDefect_proj]

/-- The matching map vanishes outside the trial cell and has the
prescribed polar on the retained input. -/
def splice : SpliceOp 𝕜 H := D.firstStage + D.secondMap

end ReserveSpliceData

end QG.Scalar.Scattering
