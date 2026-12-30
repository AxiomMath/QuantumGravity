import QG.Spectral.Perturbation

/-! Adding the bounded ordinary contribution on one fixed energy space. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral
variable {H : Hilbert}

/-- Add a bounded operator on the domain of an unbounded generator. -/
def addBoundedCollision (A : PartialOp H) (B : Op H) : PartialOp H where
  domain := A.domain
  toFun := A.toFun + B.toLinearMap.comp A.domain.subtype

theorem addBoundedCollision_graph (A : PartialOp H) (B : Op H) (v w : H.E) :
    Graph (addBoundedCollision A B) v w ↔ Graph A v (w - B v) := by
  change (∃ h : v ∈ A.domain, A ⟨v, h⟩ + B v = w) ↔ _
  exact exists_congr fun _ => eq_sub_iff_add_eq.symm

/-- The self-adjoint generator on a fixed energy space retains its domain
under a bounded self-adjoint perturbation. -/
theorem addBoundedCollision_selfAdjoint {A : PartialOp H} (hA : IsSelfAdjoint A)
    {B : Op H} (hB : IsSelfAdjoint B) : IsSelfAdjoint (addBoundedCollision A B) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  have hD : Dense ((addBoundedCollision A B).domain : Set H.E) := hA.dense_domain
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hD]
  ext ⟨v,w⟩
  rw [Submodule.mem_adjoint_iff, ← graphMem, addBoundedCollision_graph]
  have h : Graph A v (w - B v) ↔
      ∀ a b, (a,b) ∈ A.graph → ⟪b,v⟫_ℂ - ⟪a,w - B v⟫_ℂ = 0 := by
    have hgraph : A.graph = A.graph.adjoint := by
      rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,
        LinearPMap.isSelfAdjoint_def.mp hA]
    conv_lhs => rw [graphMem, hgraph, Submodule.mem_adjoint_iff]
  rw [h]
  have hadd (a b : H.E) : ⟪b + B a,v⟫_ℂ - ⟪a,w⟫_ℂ =
      ⟪b,v⟫_ℂ - ⟪a,w - B v⟫_ℂ := by
    rw [inner_add_left, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right, hB.adjoint_eq]
    abel
  constructor
  · intro h₀ a b hab
    rw [← hadd]
    apply h₀ a (b + B a)
    rw [← graphMem, addBoundedCollision_graph, add_sub_cancel_right, graphMem]
    exact hab
  · intro h₀ a b hab
    have h₁ : (a,b - B a) ∈ A.graph := by
      rwa [← graphMem, ← addBoundedCollision_graph, graphMem]
    simpa only [← hadd, sub_add_cancel] using h₀ a (b - B a) h₁

/-- The same energy-local core is a graph core after adding the bounded
ordinary contribution. -/
theorem addBoundedCollision_graphCore {A : PartialOp H} (B : Op H) {D : Set H.E}
    (hA : IsGraphCore A D) : IsGraphCore (addBoundedCollision A B) D := by
  let T := addBoundedCollision A B
  let S : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph A p.1 p.2}
  let U : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph T p.1 p.2}
  let f : H.E × H.E → H.E × H.E := fun p => (p.1, p.2 + B p.1)
  let g : H.E × H.E → H.E × H.E := fun p => (p.1, p.2 - B p.1)
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_snd.add (B.continuous.comp continuous_fst))
  have hg : Continuous g := continuous_fst.prodMk
    (continuous_snd.sub (B.continuous.comp continuous_fst))
  have hSU : f '' S ⊆ U := by
    rintro _ ⟨⟨v,w⟩, ⟨hv,hw⟩, rfl⟩
    exact ⟨hv, (addBoundedCollision_graph A B v (w + B v)).2 (by
      rw [add_sub_cancel_right]; exact hw)⟩
  have hUS : g '' U ⊆ S := by
    rintro _ ⟨⟨v,w⟩, ⟨hv,hw⟩, rfl⟩
    exact ⟨hv, (addBoundedCollision_graph A B v w).1 hw⟩
  intro v w
  rw [addBoundedCollision_graph, hA]
  change (v, w - B v) ∈ closure S ↔ (v,w) ∈ closure U
  constructor
  · intro hv
    have he : f (v, w - B v) = (v,w) := Prod.ext rfl (sub_add_cancel _ _)
    rw [← he]
    exact closure_mono hSU (image_closure_subset_closure_image hf ⟨_, hv, rfl⟩)
  · intro hv
    exact closure_mono hUS (image_closure_subset_closure_image hg ⟨_, hv, rfl⟩)

end QG.Scalar.Scattering
