import QG.Scalar.Laboratory.Dials.DialOrderedBlocks

/-! The completed product-block space is the closed span of its masked pure tensors. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition

namespace QG.Scalar.Laboratory

open ScalarModel Boson

private theorem projection_range_span {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : X → E) (hf : Total f) (P : E →L[ℂ] E) (hP : ∀ v, P (P v) = P v) :
    P.toLinearMap.range = (Submodule.span ℂ (range (P ∘ f))).topologicalClosure := by
  let U : Submodule ℂ E := Submodule.span ℂ (range f)
  let V : Submodule ℂ E := Submodule.span ℂ (range (P ∘ f))
  change P.toLinearMap.range = V.topologicalClosure
  have he : (P.toLinearMap.range : Set E) = {v | P v = v} := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact hP u
    · intro h
      exact ⟨v, h⟩
  have hClosed : IsClosed (P.toLinearMap.range : Set E) := by
    rw [he]
    exact isClosed_eq P.continuous continuous_id
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    let C := V.topologicalClosure.comap P.toLinearMap
    have hC : IsClosed (C : Set E) := V.isClosed_topologicalClosure.preimage P.continuous
    have hUV : U ≤ C := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change P (f i) ∈ V.topologicalClosure
      exact V.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
    change u ∈ C
    exact closure_minimal (show (U : Set E) ⊆ C from hUV) hC ((totalSpan f).mp hf u)
  · have hVP : V ≤ P.toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨f i, rfl⟩
    exact closure_minimal (show (V : Set E) ⊆ P.toLinearMap.range from hVP) hClosed

/-- The exact physical ordered block has a dense span of products of its
one-body windowed factors. This identifies the block on arbitrary L² inputs. -/
theorem dialOrderedMask_range_eq {n : ℕ} {S : Fin n → Set Space3} (hS : ∀ i, MeasurableSet (S i)) :
    (dialOrderedMask hS).toLinearMap.range =
      (Submodule.span ℂ (range fun f : Fin n → dialScreen =>
        dialOrderedPoint n (fun i => dialScreenMask (hS i) (f i)))).topologicalClosure := by
  let P := dialOrderedMask hS
  have hP : ∀ v, P (P v) = P v := by
    intro v
    apply (dialOrderedMask_fixed_iff hS (P v)).mpr
    filter_upwards [dialOrderedMask_rep hS v] with k hk hOut
    rwa [indicator_of_notMem hOut] at hk
  have h := projection_range_span (dialOrderedPoint n) (dialOrderedPoint_total n) P hP
  have hFun : P ∘ dialOrderedPoint n = fun f : Fin n → dialScreen =>
      dialOrderedPoint n (fun i => dialScreenMask (hS i) (f i)) :=
    funext (dialOrderedMask_point hS)
  exact h.trans (congrArg (fun g : (Fin n → dialScreen) → dialOrderedSpace n =>
    (Submodule.span ℂ (range g)).topologicalClosure) hFun)

end QG.Scalar.Laboratory
