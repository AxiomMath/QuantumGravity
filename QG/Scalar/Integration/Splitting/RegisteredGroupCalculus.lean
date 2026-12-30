import QG.Scalar.Integration.Splitting.RegisteredGroupCount
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Continuous real functions of a self-adjoint group operator preserve the grouped action. -/

noncomputable section

open scoped ContinuousFunctionalCalculus Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open private groupFamilies_limit from QG.Scalar.Integration.Splitting.RegisteredGroupCount

set_option autoImplicit false

/-- Continuous real functional calculus preserves the action at a fixed time end. -/
theorem groupFamilies_cfc {c : Constants} {x : Realized c} {out : Bool} {T : Op x.H}
    (hT : IsSelfAdjoint T) (h : FieldAction out (groupFamilies x) (groupFamilies x) T)
    (f : ℝ → ℝ) (hf : Continuous f) :
    FieldAction out (groupFamilies x) (groupFamilies x) (cfc f T) := by
  let P := groupFamilies x
  have hClosed : IsClosed {A : Op x.H | FieldAction out P P A} := by
    apply isClosed_of_closure_subset
    intro A hA
    obtain ⟨B, hB, hLim⟩ := mem_closure_iff_seq_limit.mp hA
    exact groupFamilies_limit hLim hB
  let Φ : C(spectrum ℝ T, ℝ) →⋆ₐ[ℝ] Op x.H := cfcHom hT
  have hPhi : Continuous Φ := cfcHom_continuous hT
  have hId : Φ ((ContinuousMap.id ℝ).restrict (spectrum ℝ T)) = T := cfcHom_id hT
  let F : C(spectrum ℝ T, ℝ) := ⟨_, hf.continuousOn.domRestrict⟩
  rw [cfc_apply f T hT hf.continuousOn]
  change FieldAction out P P (Φ F)
  induction F using ContinuousMap.induction_on_of_compact with
  | const r =>
    change FieldAction out P P (Φ (algebraMap ℝ _ r))
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (FieldAction.one out P).smul (r : ℂ)
  | id => rwa [hId]
  | star_id => rwa [map_star, hId, hT.star_eq]
  | add _ _ h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂
  | mul _ _ h₁ h₂ =>
    rw [map_mul]
    exact h₁.mul h₂
  | frequently g hg => exact hg.mem_of_closed (hClosed.preimage hPhi)

end QG.Scalar.Integration.RegisteredSplitting
