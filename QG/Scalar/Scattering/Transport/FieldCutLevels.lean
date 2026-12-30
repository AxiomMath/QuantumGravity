import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

/-! Orthogonal sums of binding levels and the cut action of a chain displacement. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH

open private hasSum_projections from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

set_option autoImplicit false

private theorem fieldCutProjection_starProjection {H : Hilbert} {P : Op H}
    (hP : Body.project P) [CompleteSpace P.range] : P.range.starProjection = P := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp
    (show IsStarProjection P from ⟨hP.2, hP.1⟩)
  exact h.symm

/-- The projection onto the closed sum of the ranges of the levels. -/
def fieldCutLevelSum {H : Hilbert} {ι : Type} (P : ι → Op H) : Op H :=
  (⨆ i, (P i).range).topologicalClosure.starProjection

/-- The level projections sum strongly on each input vector. -/
theorem fieldCutLevelSum_hasSum {H : Hilbert} {ι : Type} (P : ι → Op H)
    (hP : ∀ i, Body.project (P i)) (ha : Pairwise (fun i j => P i * P j = 0)) (v : H.E) :
    HasSum (fun i => P i v) (fieldCutLevelSum P v) := by
  let R (i : ι) := (P i).range
  let (i : ι) : CompleteSpace (R i) :=
    (show IsIdempotentElem (P i) from (hP i).2).isClosed_range.completeSpace_coe
  have hOrtho : Pairwise (fun i j => R i ⟂ R j) := by
    intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change ⟪P i a, P j b⟫_ℂ = 0
    rw [← (P i).adjoint_inner_right, (hP i).1.adjoint_eq]
    change ⟪a, (P i * P j) b⟫_ℂ = 0
    rw [ha hij, zero_apply, inner_zero_right]
  refine (hasSum_projections R hOrtho v).congr_fun fun i => ?_
  exact DFunLike.congr_fun (fieldCutProjection_starProjection (hP i)).symm v

theorem fieldCutLevelSum_project {H : Hilbert} {ι : Type} (P : ι → Op H) :
    Body.project (fieldCutLevelSum P) := by
  have h : IsStarProjection (fieldCutLevelSum P) := isStarProjection_starProjection
  exact ⟨h.isSelfAdjoint, h.isIdempotentElem⟩

theorem fieldCutLevelSum_norm_le_one {H : Hilbert} {ι : Type} (P : ι → Op H) :
    ‖fieldCutLevelSum P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [fieldCutLevelSum, one_mul] using
    (⨆ i, (P i).range).topologicalClosure.norm_starProjection_apply_le v

/-- Applying any one level to the closed sum recovers that level. -/
theorem fieldCutLevelSum_recover {H : Hilbert} {ι : Type} (P : ι → Op H)
    (i : ι) (hP : Body.project (P i)) : P i * fieldCutLevelSum P = P i := by
  let R (j : ι) := (P j).range
  let : CompleteSpace (R i) :=
    (show IsIdempotentElem (P i) from hP.2).isClosed_range.completeSpace_coe
  have hLe : R i ≤ (⨆ j, R j).topologicalClosure :=
    (le_iSup R i).trans (Submodule.le_topologicalClosure _)
  have hEq : (R i).starProjection = P i := fieldCutProjection_starProjection hP
  change (P i).comp (⨆ j, R j).topologicalClosure.starProjection = P i
  simpa only [hEq] using Submodule.starProjection_comp_starProjection_of_le hLe

/-- If a self-adjoint cut action fixes every level on the right, it fixes
the ranges of the forward and adjoint chain displacements. -/
theorem FieldCutAction.chain {c : Constants} {x : Realized c} {ι : Type} {S : Iso x.H x.H}
    (C : Canonical.BindingRanges.Chain x ι S) (Q : Op x.H) (hQ : IsSelfAdjoint Q)
    (hLevel : ∀ j i, C.level j i * Q = C.level j i) (hCut : FieldCutAction x Q) :
    FieldCutAction x (S.toContinuousLinearMap - 1) ∧
      FieldCutAction x (S.toContinuousLinearMap.adjoint - 1) := by
  let T := S.toContinuousLinearMap
  have hKernel (v : x.H.E) (j : ℕ) (i : ι) : C.level j i ((1 - Q) v) = 0 := by
    change C.level j i (v - Q v) = 0
    rw [map_sub, show C.level j i (Q v) = C.level j i v from DFunLike.congr_fun (hLevel j i) v,
      sub_self]
  have hForward : (T - 1) * (1 - Q) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change S ((1 - Q) v) - (1 - Q) v = 0
    exact sub_eq_zero.mpr (C.identityOutside _ (hKernel v))
  have hAdjoint : (T.adjoint - 1) * (1 - Q) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change T.adjoint ((1 - Q) v) - (1 - Q) v = 0
    exact sub_eq_zero.mpr (C.adjointFixed (hKernel v))
  have hRange (A : Op x.H) (hA : A * (1 - Q) = 0) : Q * star A = star A := by
    have h := congrArg star hA
    simp only [star_mul, star_sub, star_one, star_zero, hQ.star_eq, sub_mul, one_mul,
      sub_eq_zero] at h
    exact h.symm
  have hFixForward : Q * (T - 1) = T - 1 := by
    simpa only [star_sub, star_one, star_eq_adjoint, adjoint_adjoint] using
      hRange (T.adjoint - 1) hAdjoint
  have hFixAdjoint : Q * (T.adjoint - 1) = T.adjoint - 1 := by
    simpa only [star_sub, star_one, star_eq_adjoint] using hRange (T - 1) hForward
  exact ⟨by simpa only [hFixForward] using hCut.mul (T - 1),
    by simpa only [hFixAdjoint] using hCut.mul (T.adjoint - 1)⟩

/-- The cut action of the total level projection passes to both chain displacements. -/
theorem FieldCutAction.chain_levelSum {c : Constants} {x : Realized c} {ι : Type}
    {S : Iso x.H x.H} (C : Canonical.BindingRanges.Chain x ι S)
    (hCut : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => C.level a.1 a.2))) :
    FieldCutAction x (S.toContinuousLinearMap - 1) ∧
      FieldCutAction x (S.toContinuousLinearMap.adjoint - 1) :=
  FieldCutAction.chain C _ (fieldCutLevelSum_project _).1
    (fun j i => fieldCutLevelSum_recover (fun a : ℕ × ι => C.level a.1 a.2) (j, i)
      (C.projection j i)) hCut

end QG.Scalar.Scattering
