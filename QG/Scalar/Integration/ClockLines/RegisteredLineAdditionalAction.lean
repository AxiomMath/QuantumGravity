import QG.Scalar.Integration.ClockLines.RegisteredLineAdditional

/-! The adjoint action and range decomposition of the added read. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Partial

variable {H : Hilbert}

private theorem linePartial_initial (T : H.E →L[ℂ] E) {P : Op H}
    (hP : IsStarProjection P) (hNorm : ∀ v, ‖T v‖ = ‖P v‖) :
    T.adjoint.comp T = P := by
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_left ℂ fun u => ?_
  change ⟪u, T.adjoint (T v)⟫_ℂ = ⟪u, P v⟫_ℂ
  have hInner : ⟪T u, T v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← map_add, ← map_sub, hNorm]
  rw [T.adjoint_inner_right, hInner, ← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq,
    show P (P v) = P v from DFunLike.congr_fun hP.isIdempotentElem.eq v]

omit [CompleteSpace E] in
private theorem linePartial_comp_initial (T : H.E →L[ℂ] E)
    {P : Op H} (hP : IsStarProjection P) (hNorm : ∀ v, ‖T v‖ = ‖P v‖) :
    T.comp P = T := by
  apply ContinuousLinearMap.ext
  intro v
  change T (P v) = T v
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, hNorm, map_sub,
    show P (P v) = P v from DFunLike.congr_fun hP.isIdempotentElem.eq v, sub_self, norm_zero]

private theorem linePartial_input (T : H.E →L[ℂ] E) {P : Op H}
    (hP : IsStarProjection P) (hNorm : ∀ v, ‖T v‖ = ‖P v‖) :
    P.comp T.adjoint = T.adjoint := by
  rw [← hP.isSelfAdjoint.adjoint_eq, ← adjoint_comp, linePartial_comp_initial T hP hNorm]

private theorem linePartial_output (T : H.E →L[ℂ] E) {P : Op H}
    (hP : IsStarProjection P) (hNorm : ∀ v, ‖T v‖ = ‖P v‖) {w : E} (hw : w ∈ T.range) :
    T (T.adjoint w) = w := by
  obtain ⟨v, rfl⟩ := hw
  change T (T.adjoint (T v)) = T v
  rw [← comp_apply T.adjoint T, linePartial_initial T hP hNorm,
    ← comp_apply T P, linePartial_comp_initial T hP hNorm]

private theorem linePartial_residual (T : H.E →L[ℂ] E) {P : Op H}
    (hP : IsStarProjection P) (hNorm : ∀ v, ‖T v‖ = ‖P v‖) (w : E) :
    w - T (T.adjoint w) ∈ T.rangeᗮ := by
  rw [T.orthogonal_range]
  change T.adjoint (w - T (T.adjoint w)) = 0
  rw [map_sub, ← comp_apply, linePartial_initial T hP hNorm]
  rw [← comp_apply, linePartial_input T hP hNorm, sub_self]

end Partial

variable {R : completedHilbert.E →L[ℂ] E} {W : Submodule ℂ E} {A : Op completedHilbert}
    (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ))

/-- An isometry preserving the spatial subspace and covering the original
range sends added vectors back into the added range. -/
theorem lineAdditional_action (hA : IsStarProjection A) (G : E →ₗᵢ[ℂ] E) (hW : Set.MapsTo G W W)
    (hOriginal : ∀ v, ∃ w, G (R w) = R v) (v : completedHilbert.E) :
    let D := lineAdditional e
    D (D.adjoint (G (D v))) = G (D v) ∧
      A (D.adjoint (G (D v))) = D.adjoint (G (D v)) := by
  let D := lineAdditional e
  have hD : D.range = W ⊓ R.rangeᗮ := lineAdditional_range e
  have hSource : D v ∈ W ⊓ R.rangeᗮ := hD ▸ ⟨v, rfl⟩
  have hTarget : G (D v) ∈ D.range := by
    rw [hD]
    refine ⟨hW hSource.1, (R.range.mem_orthogonal _).mpr ?_⟩
    rintro _ ⟨u, rfl⟩
    change ⟪R u, G (D v)⟫_ℂ = 0
    obtain ⟨w, hw⟩ := hOriginal u
    rw [← hw, G.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal (show R w ∈ R.range from ⟨w, rfl⟩) hSource.2
  exact ⟨linePartial_output D hA (lineAdditional_norm e) hTarget,
    DFunLike.congr_fun (linePartial_input D hA (lineAdditional_norm e)) (G (D v))⟩

/-- The two adjoint-projected components cover the entire spatial subspace. -/
theorem lineAdditional_onto_sum (hA : IsStarProjection A) (hRW : R.range ≤ W) {P : Op completedHilbert}
    (hP : IsStarProjection P) (hRNorm : ∀ v, ‖R v‖ = ‖P v‖) {w : E} (hw : w ∈ W) :
    let D := lineAdditional e
    w = R (R.adjoint w) + D (D.adjoint w) := by
  let D := lineAdditional e
  let r := R (R.adjoint w)
  have hr : r ∈ R.range := ⟨R.adjoint w, rfl⟩
  have hD : D.range = W ⊓ R.rangeᗮ := lineAdditional_range e
  have hResidual : w - r ∈ D.range := by
    rw [hD]
    exact ⟨W.sub_mem hw (hRW hr), linePartial_residual R hP hRNorm w⟩
  have hZero : D.adjoint r = 0 := by
    have hOrth : r ∈ D.rangeᗮ := by
      apply (D.range.mem_orthogonal _).mpr
      intro y hy
      rw [hD] at hy
      exact Submodule.inner_left_of_mem_orthogonal hr hy.2
    rw [D.orthogonal_range] at hOrth
    exact hOrth
  change w = r + D (D.adjoint w)
  calc
    w = r + (w - r) := by abel
    _ = r + D (D.adjoint (w - r)) :=
      congrArg (fun z => r + z) (linePartial_output D hA (lineAdditional_norm e) hResidual).symm
    _ = r + D (D.adjoint w) := by rw [map_sub, hZero, sub_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
