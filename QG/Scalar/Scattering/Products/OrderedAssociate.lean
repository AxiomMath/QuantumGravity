import QG.Scalar.Scattering.Products.OrderedTensor
import QG.Scalar.Scattering.Products.OrderedGram
import QG.Scalar.Scattering.Products.OrderedExtension

/-! Reassociation and swap on completed ordered tensors. -/

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Scattering

open private extendHilbertFamily from QG.Scalar.Scattering.Products.OrderedExtension

variable {E F G : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private theorem exists_orderedGramMap {ι U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (p : ι → U) (q : ι → V) (h : ∀ a b, ⟪q a, q b⟫_ℂ = ⟪p a, p b⟫_ℂ) :
    ∃ T : U →L[ℂ] V, (∀ a, T (p a) = q a) ∧ ‖T‖ ≤ 1 := by
  have hNorm (k : ℕ) (a : Fin k → ι) (z : Fin k → ℂ) :
      ‖∑ i, z i • q (a i)‖ ≤ 1 * ‖∑ i, z i • p (a i)‖ := by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← orderedForm_inner (fun i => q (a i)) z, ← orderedForm_inner (fun i => p (a i)) z]
    simp only [h, le_refl]
  obtain ⟨T, hT, hBound⟩ := extendHilbertFamily p q zero_le_one hNorm
  exact ⟨T, hT, ContinuousLinearMap.opNorm_le_bound _ zero_le_one hBound⟩

private def leftAssociated (a : E × F × G) : OrderedTensor (OrderedTensor E F) G :=
  orderedPure (orderedPure a.1 a.2.1) a.2.2

private def rightAssociated (a : E × F × G) : OrderedTensor E (OrderedTensor F G) :=
  orderedPure a.1 (orderedPure a.2.1 a.2.2)

private theorem associated_inner (a b : E × F × G) :
    ⟪leftAssociated a, leftAssociated b⟫_ℂ = ⟪rightAssociated a, rightAssociated b⟫_ℂ := by
  simp only [leftAssociated, rightAssociated, orderedPure_inner, mul_assoc]

/-- Reassociate a tensor by grouping its first two factors. -/
def orderedAssociate : OrderedTensor E (OrderedTensor F G) →L[ℂ] OrderedTensor (OrderedTensor E F) G :=
  (exists_orderedGramMap rightAssociated leftAssociated associated_inner).choose

@[simp] theorem orderedAssociate_pure (x : E) (y : F) (z : G) :
    orderedAssociate (orderedPure x (orderedPure y z)) = orderedPure (orderedPure x y) z :=
  (exists_orderedGramMap rightAssociated leftAssociated associated_inner).choose_spec.1 (x, y, z)

theorem orderedAssociate_norm_le : ‖orderedAssociate (E := E) (F := F) (G := G)‖ ≤ 1 :=
  (exists_orderedGramMap rightAssociated leftAssociated associated_inner).choose_spec.2

/-- Reassociate a tensor by grouping its last two factors. -/
def orderedUnassociate : OrderedTensor (OrderedTensor E F) G →L[ℂ] OrderedTensor E (OrderedTensor F G) :=
  (exists_orderedGramMap leftAssociated rightAssociated (fun a b => (associated_inner a b).symm)).choose

@[simp] theorem orderedUnassociate_pure (x : E) (y : F) (z : G) :
    orderedUnassociate (orderedPure (orderedPure x y) z) = orderedPure x (orderedPure y z) :=
  (exists_orderedGramMap leftAssociated rightAssociated
    (fun a b => (associated_inner a b).symm)).choose_spec.1 (x, y, z)

theorem orderedUnassociate_norm_le : ‖orderedUnassociate (E := E) (F := F) (G := G)‖ ≤ 1 :=
  (exists_orderedGramMap leftAssociated rightAssociated
    (fun a b => (associated_inner a b).symm)).choose_spec.2

/-- Swap the two factors of a completed tensor product. -/
def orderedSwap : OrderedTensor E F →L[ℂ] OrderedTensor F E :=
  (TensorProduct.commIsometry ℂ E F).toLinearIsometry.completion.toContinuousLinearMap

@[simp] theorem orderedSwap_pure (x : E) (y : F) :
    orderedSwap (orderedPure x y) = orderedPure y x := by
  simp [orderedSwap, orderedPure]

theorem orderedSwap_norm_le : ‖orderedSwap (E := E) (F := F)‖ ≤ 1 :=
  (TensorProduct.commIsometry ℂ E F).toLinearIsometry.completion.norm_toContinuousLinearMap_le

/-- Tests against elementary tensors from the two families separate vectors
in their closed linear span. -/
theorem orderedPure_ext_span {ι κ : Type} (p : ι → E) (q : κ → F) {u v : OrderedTensor E F}
    (hu : u ∈ (Submodule.span ℂ (Set.range
      (fun z : ι × κ => orderedPure (p z.1) (q z.2)))).topologicalClosure)
    (hv : v ∈ (Submodule.span ℂ (Set.range
      (fun z : ι × κ => orderedPure (p z.1) (q z.2)))).topologicalClosure)
    (he : ∀ i j, ⟪orderedPure (p i) (q j), u⟫_ℂ = ⟪orderedPure (p i) (q j), v⟫_ℂ) :
    u = v := by
  let A := Submodule.span ℂ (Set.range (fun z : ι × κ => orderedPure (p z.1) (q z.2)))
  have hker : A.topologicalClosure ≤ (innerSL ℂ (u - v)).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (innerSL ℂ (u - v)).isClosed_ker
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change ⟪u - v, orderedPure (p i) (q j)⟫_ℂ = 0
    rw [inner_eq_zero_symm, inner_sub_right, he, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hker (A.topologicalClosure.sub_mem hu hv)))

end QG.Scalar.Scattering
