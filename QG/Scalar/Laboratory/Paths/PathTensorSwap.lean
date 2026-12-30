import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Swap of one physical tensor factor with an ordinary memory. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Recognition Witness

variable {M S H Y N : Hilbert}

/-- Products of three factors are total under either iterated split. -/
theorem pathTripleTotal (F : Split M S H) (J : Split H N Y) :
    Total (fun z : M.E × S.E × N.E => J.pair (F.pair z.1 z.2.1) z.2.2) := by
  apply (totalSpan _).mpr
  let span := Submodule.span ℂ (Set.range fun z : M.E × S.E × N.E =>
    J.pair (F.pair z.1 z.2.1) z.2.2)
  have hmem (x : H.E) (z : N.E) : J.pair x z ∈ span.topologicalClosure := by
    have hclosed : IsClosed {x | pairWith J z x ∈ span.topologicalClosure} :=
      span.isClosed_topologicalClosure.preimage (pairWith J z).continuous
    apply hclosed.closure_subset_iff.mpr ?_ (F.full x)
    change Submodule.span ℂ {v | ∃ a b, v = F.pair a b} ≤
      span.topologicalClosure.comap (pairWith J z).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    exact span.le_topologicalClosure (Submodule.subset_span ⟨(a,b,z),rfl⟩)
  apply Dense.of_closure
  apply J.full.mono
  change Submodule.span ℂ {v | ∃ a b, v = J.pair a b} ≤ span.topologicalClosure
  exact Submodule.span_le.mpr (by rintro _ ⟨x,z,rfl⟩; exact hmem x z)

variable (F : Split M S H) (J : Split H M Y)

private theorem pathTripleFlipTotal :
    Total (fun z : M.E × S.E × M.E => J.pair (F.pair z.2.2 z.2.1) z.1) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (pathTripleTotal F J)).mono
  apply Submodule.span_mono
  rintro _ ⟨⟨a,s,b⟩,rfl⟩
  exact ⟨(b,s,a),rfl⟩

private theorem pathTensorSwap_exists :
    ∃ U : Unitary Y Y, ∀ a s b, U (J.pair (F.pair a s) b) = J.pair (F.pair b s) a := by
  obtain ⟨U, hU⟩ := totalEquiv (pathTripleTotal F J) (pathTripleFlipTotal F J)
    (by ext a b; simp only [Matrix.gram_apply, J.inner, F.inner]; ring)
  exact ⟨U, fun a s b => hU (a,s,b)⟩

/-- The reset exchanges the two copies of the same coordinate space,
with the actual field spectator in its original tensor factor. -/
def pathTensorSwap : Unitary Y Y := (pathTensorSwap_exists F J).choose

theorem pathTensorSwap_pair (a : M.E) (s : S.E) (b : M.E) :
    pathTensorSwap F J (J.pair (F.pair a s) b) = J.pair (F.pair b s) a :=
  (pathTensorSwap_exists F J).choose_spec a s b

/-- Conjugation by the reset moves the memory observable into the field
and exchanges the field observable, keeping its spectator observable. -/
theorem pathTensorSwap_pull (A B : Op M) (C : Op S) :
    pullOp (pathTensorSwap F J) (J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B) =
      J.left.pull (F.left.pull B * F.right.pull C) * J.right.pull A := by
  apply onTotal (pathTripleTotal F J)
  rintro ⟨a,s,b⟩
  let U := pathTensorSwap F J
  change U.symm ((J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B)
    (U (J.pair (F.pair a s) b))) =
    (J.left.pull (F.left.pull B * F.right.pull C) * J.right.pull A)
      (J.pair (F.pair a s) b)
  simp only [U, pathTensorSwap_pair, mul_apply_eq_comp, J.second, J.first, F.second, F.first]
  exact (pathTensorSwap F J).symm_apply_eq.mpr (pathTensorSwap_pair F J (B a) (C s) (A b)).symm

/-- The swapped product has the exact factorization for any pure field
vector, including an entangled field-spectator input. -/
theorem pathTensorSwap_read (A B : Op M) (C : Op S) (o : H.E) (p : M.E) :
    ev (pathTensorSwap F J (J.pair o p))
        (J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B) =
      ev p A * ev o (F.left.pull B * F.right.pull C) := by
  have h := congrArg (ev (J.pair o p)) (pathTensorSwap_pull F J A B C)
  unfold ev at h ⊢
  change ⟪J.pair o p, (pathTensorSwap F J).symm
    ((J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B)
      (pathTensorSwap F J (J.pair o p)))⟫_ℂ = _ at h
  rw [← (pathTensorSwap F J).inner_map_map, LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, mul_apply_eq_comp, J.second, J.first, J.inner, mul_comm]

end QG.Scalar.Laboratory
