import QG.Spectral.Diagonal
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.WeakDual

/-! A bounded family of Galerkin graph solutions gives a solution of the full graph equations. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
namespace QG.Spectral
open ScalarModel

variable {H : Hilbert} {ι : Type*}

private def vectorOfWeakDual (u : WeakDual ℂ H.E) : H.E :=
  (InnerProductSpace.toDual ℂ H.E).symm u.toStrongDual

private def weakDualOfVector (v : H.E) : WeakDual ℂ H.E :=
  (InnerProductSpace.toDual ℂ H.E v).toWeakDual

private theorem vectorOfWeakDual_weakDualOfVector (v : H.E) :
    vectorOfWeakDual (weakDualOfVector v) = v := by
  rw [vectorOfWeakDual, weakDualOfVector, StrongDual.toStrongDual_toWeakDual,
    LinearIsometryEquiv.symm_apply_apply]

private theorem inner_vectorOfWeakDual (u : WeakDual ℂ H.E) (v : H.E) :
    ⟪vectorOfWeakDual u, v⟫_ℂ = u v :=
  InnerProductSpace.toDual_symm_apply

private theorem inner_vectorOfWeakDual_right (u : WeakDual ℂ H.E) (v : H.E) :
    ⟪v, vectorOfWeakDual u⟫_ℂ = conj (u v) := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) (inner_vectorOfWeakDual u v)

private def weakDualBall (H : Hilbert) (r : ℝ) : Set (WeakDual ℂ H.E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H.E) r

private theorem mem_weakDualBall {u : WeakDual ℂ H.E} {r : ℝ} :
    u ∈ weakDualBall H r ↔ ‖vectorOfWeakDual u‖ ≤ r := by
  rw [weakDualBall, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
    vectorOfWeakDual, LinearIsometryEquiv.norm_map]

private theorem isCompact_weakDualBall (r : ℝ) : IsCompact (weakDualBall H r) :=
  WeakDual.isCompact_closedBall _ _

/-- A closed linear graph remains closed in the product weak topology, realized here
by the weak dual through the Riesz isometry. -/
private theorem isClosed_weakGraph {A : PartialOp H} (hA : A.IsClosed) :
    IsClosed {p : WeakDual ℂ H.E × WeakDual ℂ H.E |
      Graph A (vectorOfWeakDual p.1) (vectorOfWeakDual p.2)} := by
  let V := WithLp 2 (H.E × H.E)
  let G : Submodule ℂ V := A.graph.comap (WithLp.linearEquiv 2 ℂ (H.E × H.E)).toLinearMap
  have hG : IsClosed (G : Set V) := hA.preimage (WithLp.prod_continuous_ofLp 2 H.E H.E)
  have hG' : Gᗮᗮ = G := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hG.submodule_topologicalClosure_eq]
  have he : {p : WeakDual ℂ H.E × WeakDual ℂ H.E |
      Graph A (vectorOfWeakDual p.1) (vectorOfWeakDual p.2)} =
      ⋂ q : Gᗮ, {p | p.1 (q : V).ofLp.1 + p.2 (q : V).ofLp.2 = 0} := by
    ext p
    rw [Set.mem_iInter]
    change Graph A (vectorOfWeakDual p.1) (vectorOfWeakDual p.2) ↔ _
    rw [Recognition.graphMem]
    change WithLp.toLp 2 (vectorOfWeakDual p.1, vectorOfWeakDual p.2) ∈ G ↔ _
    constructor
    · intro hp q
      have hmem : WithLp.toLp 2 (vectorOfWeakDual p.1, vectorOfWeakDual p.2) ∈ Gᗮᗮ :=
        hG'.symm ▸ hp
      have hinner := (Submodule.mem_orthogonal' _ _).mp hmem q q.property
      simpa only [Set.mem_ofPred_eq, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
        inner_vectorOfWeakDual] using hinner
    · intro hp
      rw [← hG', Submodule.mem_orthogonal']
      intro q hq
      simpa only [Set.mem_ofPred_eq, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
        inner_vectorOfWeakDual] using hp ⟨q, hq⟩
  rw [he]
  exact isClosed_iInter fun q => isClosed_eq
    (((WeakDual.eval_continuous (q : V).ofLp.1).comp continuous_fst).add
      ((WeakDual.eval_continuous (q : V).ofLp.2).comp continuous_snd)) continuous_const

private theorem exists_graph_of_finite_weak_tests {A D : PartialOp H}
    (hA : A.IsClosed) (hD : D.IsClosed) (test : ι → H.E × H.E × H.E → ℂ)
    (hcont : ∀ i, Continuous fun p : WeakDual ℂ H.E × WeakDual ℂ H.E × WeakDual ℂ H.E =>
      test i (vectorOfWeakDual p.1, vectorOfWeakDual p.2.1, vectorOfWeakDual p.2.2))
    (f : ι → ℂ) {C₁ C₂ C₃ : ℝ}
    (h : ∀ s : Finset ι, ∃ x y z : H.E, Graph A x y ∧ Graph D x z ∧
      ‖x‖ ≤ C₁ ∧ ‖y‖ ≤ C₂ ∧ ‖z‖ ≤ C₃ ∧ ∀ i ∈ s, test i (x, y, z) = f i) :
    ∃ x y z : H.E, Graph A x y ∧ Graph D x z ∧
      ‖x‖ ≤ C₁ ∧ ‖y‖ ≤ C₂ ∧ ‖z‖ ≤ C₃ ∧ ∀ i, test i (x, y, z) = f i := by
  let W := WeakDual ℂ H.E
  let P : Set (W × W × W) :=
    {p | Graph A (vectorOfWeakDual p.1) (vectorOfWeakDual p.2.1)}
  let Q : Set (W × W × W) :=
    {p | Graph D (vectorOfWeakDual p.1) (vectorOfWeakDual p.2.2)}
  let K := (weakDualBall H C₁ ×ˢ (weakDualBall H C₂ ×ˢ weakDualBall H C₃)) ∩ (P ∩ Q)
  have hP : IsClosed P := (isClosed_weakGraph hA).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hQ : IsClosed Q := (isClosed_weakGraph hD).preimage
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hK : IsCompact K := ((isCompact_weakDualBall C₁).prod
    ((isCompact_weakDualBall C₂).prod (isCompact_weakDualBall C₃))).inter_right (hP.inter hQ)
  let S (i : ι) : Set (W × W × W) :=
    {p | test i (vectorOfWeakDual p.1, vectorOfWeakDual p.2.1, vectorOfWeakDual p.2.2) = f i}
  have hS (i : ι) : IsClosed (S i) := isClosed_eq (hcont i) continuous_const
  obtain ⟨p, hp, hpi⟩ := hK.inter_iInter_nonempty S hS fun s => by
    obtain ⟨x, y, z, hx, hd, hb₁, hb₂, hb₃, hy⟩ := h s
    let q : W × W × W := (weakDualOfVector x, weakDualOfVector y, weakDualOfVector z)
    refine ⟨q, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · apply mem_weakDualBall.mpr
      change ‖vectorOfWeakDual (weakDualOfVector x)‖ ≤ C₁
      rwa [vectorOfWeakDual_weakDualOfVector]
    · apply mem_weakDualBall.mpr
      change ‖vectorOfWeakDual (weakDualOfVector y)‖ ≤ C₂
      rwa [vectorOfWeakDual_weakDualOfVector]
    · apply mem_weakDualBall.mpr
      change ‖vectorOfWeakDual (weakDualOfVector z)‖ ≤ C₃
      rwa [vectorOfWeakDual_weakDualOfVector]
    · change Graph A (vectorOfWeakDual (weakDualOfVector x)) (vectorOfWeakDual (weakDualOfVector y))
      rwa [vectorOfWeakDual_weakDualOfVector, vectorOfWeakDual_weakDualOfVector]
    · change Graph D (vectorOfWeakDual (weakDualOfVector x)) (vectorOfWeakDual (weakDualOfVector z))
      rwa [vectorOfWeakDual_weakDualOfVector, vectorOfWeakDual_weakDualOfVector]
    · refine Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_
      change test i (vectorOfWeakDual (weakDualOfVector x), vectorOfWeakDual (weakDualOfVector y),
        vectorOfWeakDual (weakDualOfVector z)) = f i
      simpa only [vectorOfWeakDual_weakDualOfVector] using hy i hi
  exact ⟨_, _, _, hp.2.1, hp.2.2, mem_weakDualBall.mp hp.1.1, mem_weakDualBall.mp hp.1.2.1,
    mem_weakDualBall.mp hp.1.2.2, fun i => Set.mem_iInter.mp hpi i⟩

/-- Uniformly bounded solutions to every finite family of input inner-product
tests give a solution to the two closed graph equations satisfying every test. -/
theorem exists_graph_of_finite_inner_tests (u : ι → H.E) {A D : PartialOp H}
    (hA : A.IsClosed) (hD : D.IsClosed) (f : ι → ℂ) {C₁ C₂ C₃ : ℝ}
    (h : ∀ s : Finset ι, ∃ x y z : H.E, Graph A x y ∧ Graph D x z ∧
      ‖x‖ ≤ C₁ ∧ ‖y‖ ≤ C₂ ∧ ‖z‖ ≤ C₃ ∧ ∀ i ∈ s, ⟪u i, x⟫_ℂ = f i) :
    ∃ x y z : H.E, Graph A x y ∧ Graph D x z ∧
      ‖x‖ ≤ C₁ ∧ ‖y‖ ≤ C₂ ∧ ‖z‖ ≤ C₃ ∧ ∀ i, ⟪u i, x⟫_ℂ = f i := by
  let test (i : ι) (p : H.E × H.E × H.E) : ℂ := ⟪u i, p.1⟫_ℂ
  refine exists_graph_of_finite_weak_tests hA hD test (fun i => ?_) f h
  simp only [test, inner_vectorOfWeakDual_right]
  exact Complex.continuous_conj.comp ((WeakDual.eval_continuous (u i)).comp continuous_fst)

/-- Uniform bounds on finite coordinate tests suffice for a solution of two closed graph
constraints, with the same bound on the second graph's output. -/
theorem exists_graph_of_finite_coordinates (b : HilbertBasis ι ℂ H.E) {T D : PartialOp H}
    (hT : T.IsClosed) (hD : D.IsClosed) (f : H.E) {C₁ C₂ C₃ : ℝ}
    (h : ∀ s : Finset ι, ∃ x y z : H.E, Graph T x y ∧ Graph D x z ∧
      ‖x‖ ≤ C₁ ∧ ‖y‖ ≤ C₂ ∧ ‖z‖ ≤ C₃ ∧ ∀ i ∈ s, b.repr y i = b.repr f i) :
    ∃ x z : H.E, Graph T x f ∧ Graph D x z ∧ ‖z‖ ≤ C₃ := by
  let test (i : ι) (p : H.E × H.E × H.E) : ℂ := b.repr p.2.1 i
  have hcont (i : ι) : Continuous fun p : WeakDual ℂ H.E × WeakDual ℂ H.E × WeakDual ℂ H.E =>
      test i (vectorOfWeakDual p.1, vectorOfWeakDual p.2.1, vectorOfWeakDual p.2.2) := by
    simp only [test, b.repr_apply_apply, inner_vectorOfWeakDual_right]
    exact Complex.continuous_conj.comp
      ((WeakDual.eval_continuous (b i)).comp (continuous_fst.comp continuous_snd))
  obtain ⟨x, y, z, hx, hz, _, _, hb, hy⟩ :=
    exists_graph_of_finite_weak_tests hT hD test hcont (fun i => b.repr f i) h
  have he : y = f := b.repr.injective (lp.ext (funext hy))
  exact ⟨x, z, he ▸ hx, hz, hb⟩

end QG.Spectral
