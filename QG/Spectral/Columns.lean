import QG.Spectral.Diagonal

/-! A Hermitian matrix with finitely supported columns determines a closed symmetric graph. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace lp
namespace QG.Spectral
open ScalarModel
open QG.Recognition (graphMem graphValue)

variable {H : Hilbert} {ι : Type}

private theorem symmetric_graph_closure {A : PartialOp H} (hs : A.IsFormalAdjoint A) :
    ∀ p ∈ A.graph.topologicalClosure, ∀ q ∈ A.graph.topologicalClosure,
      ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ := by
  let G : Set (H.E × H.E) := A.graph
  let S : Set ((H.E × H.E) × (H.E × H.E)) :=
    {pq | ⟪pq.1.2, pq.2.1⟫_ℂ = ⟪pq.1.1, pq.2.2⟫_ℂ}
  have hc : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : G ×ˢ G ⊆ S := by
    rintro ⟨⟨v, w⟩, ⟨x, y⟩⟩ ⟨hp, hq⟩
    obtain ⟨hv, rfl⟩ := graphMem.mpr hp
    obtain ⟨hx, rfl⟩ := graphMem.mpr hq
    exact hs ⟨v, hv⟩ ⟨x, hx⟩
  intro p hp q hq
  have hpq : (p, q) ∈ closure (G ×ˢ G) := by
    rw [closure_prod_eq]
    exact ⟨hp, hq⟩
  exact closure_minimal hsub hc hpq

/-- The closure of a densely defined symmetric graph is a symmetric operator
whose original domain is a graph core. -/
private theorem exists_closed_symmetric_graph {A : PartialOp H}
    (hd : Dense (A.domain : Set H.E)) (hs : A.IsFormalAdjoint A) :
    ∃ S : PartialOp H, S.IsClosed ∧ S.IsFormalAdjoint S ∧
      IsGraphCore S (A.domain : Set H.E) ∧ ∀ v w, Graph A v w → Graph S v w := by
  let G := A.graph.topologicalClosure
  have hsym := symmetric_graph_closure hs
  have hvertical (p : H.E × H.E) (hp : p ∈ G) (hzero : p.1 = 0) : p.2 = 0 := by
    apply hd.eq_of_inner_left ℂ
    intro v hv
    have hq : (v, A ⟨v, hv⟩) ∈ G :=
      A.graph.le_topologicalClosure (graphMem.mp ⟨hv, rfl⟩)
    have he := hsym p hp _ hq
    simpa only [hzero, inner_zero_left] using he
  let S := G.toLinearPMap
  have he : S.graph = G := G.toLinearPMap_graph_eq hvertical
  have hle (v w : H.E) (hvw : Graph A v w) : Graph S v w :=
    graphMem.mpr (he.symm ▸ A.graph.le_topologicalClosure (graphMem.mp hvw))
  refine ⟨S, ?_, ?_, ?_, hle⟩
  · change IsClosed (S.graph : Set (H.E × H.E))
    rw [he]
    exact isClosed_closure
  · intro v w
    have hp : ((v : H.E), S v) ∈ G := he ▸ graphMem.mp ⟨v.property, rfl⟩
    have hq : ((w : H.E), S w) ∈ G := he ▸ graphMem.mp ⟨w.property, rfl⟩
    exact hsym _ hp _ hq
  · have hrestrict : {p : H.E × H.E | p.1 ∈ (A.domain : Set H.E) ∧ Graph S p.1 p.2} =
        (A.graph : Set (H.E × H.E)) := by
      ext ⟨v, w⟩
      constructor
      · rintro ⟨hv, hg⟩
        have ha : Graph A v (A ⟨v, hv⟩) := ⟨hv, rfl⟩
        have hb := hle _ _ ha
        exact graphMem.mp ⟨hv, (graphValue hb hg.choose).symm.trans hg.choose_spec⟩
      · intro hp
        have hg := graphMem.mpr hp
        exact ⟨hg.choose, hle _ _ hg⟩
    intro v w
    rw [hrestrict, graphMem, he]
    rfl

private theorem finiteColumn_memℓp {T : ι → ι → ℂ}
    (hcol : ∀ n, ∃ s : Finset ι, ∀ m, T m n ≠ 0 → m ∈ s) (n : ι) :
    Memℓp (fun m => T m n) 2 := by
  obtain ⟨s, hs⟩ := hcol n
  have hm : Memℓp (fun m => T m n) 0 := memℓp_zero (s.finite_toSet.subset fun m hm => hs m hm)
  exact hm.of_exponent_ge (by positivity)

/-- A Hermitian matrix with finitely supported columns acts on the algebraic
basis span. Its graph closure preserves the columns and has that span as a core. -/
theorem exists_closed_symmetric_columns (b : HilbertBasis ι ℂ H.E) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m)
    (hcol : ∀ n, ∃ s : Finset ι, ∀ m, T m n ≠ 0 → m ∈ s) :
    ∃ A : PartialOp H, A.IsClosed ∧ A.IsFormalAdjoint A ∧
      IsGraphCore A (Submodule.span ℂ (Set.range b) : Set H.E) ∧
      ∀ n, ∃ y, Graph A (b n) y ∧ ∀ m, b.repr y m = T m n := by
  let P := Submodule.span ℂ (Set.range b)
  let B : Module.Basis ι ℂ P := Module.Basis.span b.orthonormal.linearIndependent
  let col (n : ι) : H.E := b.repr.symm ⟨fun m => T m n, finiteColumn_memℓp hcol n⟩
  have hrepr (n m : ι) : b.repr (col n) m = T m n := by
    change b.repr (b.repr.symm ⟨fun i => T i n, finiteColumn_memℓp hcol n⟩) m = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  let L : P →ₗ[ℂ] H.E := B.constr ℂ col
  have hB (n : ι) : (B n : H.E) = b n :=
    Module.Basis.coe_span_apply b.orthonormal.linearIndependent n
  have hL (n : ι) : L (B n) = col n := B.constr_basis ℂ col n
  let A₀ : PartialOp H := ⟨P, L⟩
  have hentry (m n : ι) : ⟪L (B m), (B n : H.E)⟫_ℂ = ⟪(B m : H.E), L (B n)⟫_ℂ := by
    rw [hL, hL, hB, hB]
    have hv : ⟪b n, col m⟫_ℂ = T n m := (b.repr_apply_apply _ _).symm.trans (hrepr m n)
    have hw : ⟪b m, col n⟫_ℂ = T m n := (b.repr_apply_apply _ _).symm.trans (hrepr n m)
    calc
      ⟪col m, b n⟫_ℂ = conj (T n m) := by
        simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hv
      _ = T m n := hT n m
      _ = ⟪b m, col n⟫_ℂ := hw.symm
  have extend (u v : H.E) (he : ∀ n, ⟪u, (B n : H.E)⟫_ℂ = ⟪v, L (B n)⟫_ℂ) (x : P) :
      ⟪u, (x : H.E)⟫_ℂ = ⟪v, L x⟫_ℂ := by
    let M := (innerSL ℂ u).toLinearMap.comp P.subtype
    let N := (innerSL ℂ v).toLinearMap.comp L
    have hMN : M = N := B.ext he
    exact congrArg (fun M : P →ₗ[ℂ] ℂ => M x) hMN
  have hsym : A₀.IsFormalAdjoint A₀ := by
    intro x y
    change ⟪L x, (y : H.E)⟫_ℂ = ⟪(x : H.E), L y⟫_ℂ
    have hrow (n : ι) : ⟪L (B n), (y : H.E)⟫_ℂ = ⟪(B n : H.E), L y⟫_ℂ :=
      extend _ _ (hentry n) y
    have hxy := extend (L y) (y : H.E) (fun n => by
      simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (hrow n)).symm) x
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hxy).symm
  have hP : Dense (P : Set H.E) := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  obtain ⟨A, hclosed, hsymA, hcore, hle⟩ := exists_closed_symmetric_graph (A := A₀) hP hsym
  refine ⟨A, hclosed, hsymA, hcore, fun n => ⟨col n, hle _ _ ?_, hrepr n⟩⟩
  rw [← hB n]
  exact ⟨(B n).property, hL n⟩

end QG.Spectral
