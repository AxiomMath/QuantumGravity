import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extension of a bounded relative error on the collision core. -/
noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical.RadialGroup

variable {c : Constants} {x : Realized c}

/-- A relative norm estimate on the core factors through the weighted
input as a bounded operator on the original Hilbert carrier. -/
theorem rareReturn_relative_factor (W : Op x.H)
    (E : collisionCoreSubmodule x →ₗ[ℂ] x.H.E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : collisionCoreSubmodule x, ‖E u‖ ≤ C * ‖W u‖) :
    ∃ D : Op x.H, ‖D‖ ≤ C ∧ ∀ u : collisionCoreSubmodule x, D (W u) = E u := by
  let S := W.toLinearMap.comp (collisionCoreSubmodule x).subtype
  let R := LinearMap.range S
  let K := R.topologicalClosure
  let j : collisionCoreSubmodule x →ₗ[ℂ] K := S.codRestrict K
    (fun v => R.le_topologicalClosure (LinearMap.mem_range_self S v))
  have hsurj : Function.Surjective S.rangeRestrict := by
    rintro ⟨z, v, hv⟩
    exact ⟨v, Subtype.ext hv⟩
  have hj : DenseRange j := by
    change DenseRange (Set.inclusion (s := (R : Set x.H.E)) (t := (K : Set x.H.E))
      R.le_topologicalClosure ∘ S.rangeRestrict)
    exact ((denseRange_inclusion_iff R.le_topologicalClosure).2 Set.Subset.rfl).comp
      hsurj.denseRange (by fun_prop)
  let _ : CompleteSpace K := R.isClosed_topologicalClosure.completeSpace_coe
  let D := (E.extendOfNorm j).comp K.orthogonalProjectionOnto
  have hD : ‖E.extendOfNorm j‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hj hC h
  have hproj (v : collisionCoreSubmodule x) : K.orthogonalProjectionOnto (W v) = j v :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (j v)
  refine ⟨D, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_, ?_⟩
  · exact (mul_le_mul hD K.orthogonalProjectionOnto_norm_le (norm_nonneg K.orthogonalProjectionOnto) hC).trans_eq (mul_one C)
  · intro v
    change E.extendOfNorm j (K.orthogonalProjectionOnto (W v)) = E v
    rw [hproj, LinearMap.extendOfNorm_eq hj ⟨C, h⟩]

/-- A core norm bound for the relative commutator preserves the weight
at both signs without a bounded generator hypothesis. -/
theorem rareReturn_flow_propagate_of_core_bound (F : Flow x) (W : Op x.H)
    (Wc : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x)
    (X : collisionCoreSubmodule x →ₗ[ℂ] x.H.E) (hWc : ∀ u, (Wc u : x.H.E) = W u)
    (hX : ∀ u : collisionCoreSubmodule x, HasDerivAt (fun t => F.run t (u : x.H.E)) (X u) 0)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖W (X u) - X (Wc u)‖ ≤ C * ‖W u‖)
    (t : ℝ) (u : x.H.E) :
    ‖W (F.run t u)‖ ≤ Real.exp (C * |t|) * ‖W u‖ := by
  let E := W.toLinearMap.comp X - X.comp Wc
  obtain ⟨D, hD, hidentity⟩ := rareReturn_relative_factor W E hC h
  have hcore : ∀ v ∈ collisionCore x, ∀ y, HasDerivAt (fun t => F.run t v) y 0 →
      W v ∈ collisionCore x ∧ HasDerivAt (fun t => F.run t (W v)) (W y - D (W v)) 0 := by
    intro v hv y hy
    let a : collisionCoreSubmodule x := ⟨v, hv⟩
    have hy' : y = X a := hy.unique (hX a)
    have hd := hidentity a
    change D (W v) = W (X a) - X (Wc a) at hd
    have ha : W v = (Wc a : x.H.E) := (hWc a).symm
    refine ⟨ha ▸ (Wc a).property, ?_⟩
    rw [hy', hd, sub_sub_cancel, ha]
    exact hX (Wc a)
  exact (rareReturn_flow_propagate_weight F W D hcore t u).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hD (abs_nonneg _)))
      (norm_nonneg _))

end QG.Scalar.Fields
