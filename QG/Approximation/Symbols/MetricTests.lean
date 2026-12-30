import QG.Approximation.Symbols.Separable
import QG.Approximation.Symbols.ShapeTopology

/-! Total boundedness under a finite list of metric controls. -/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace QG.Approximation
open ScalarModel

variable {X Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {S : Set X} {f : X → Y} {g : X → Z}

theorem tb_factor (hf : TotallyBounded (f '' S))
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S,
      dist (f x) (f y) ≤ δ → dist (g x) (g y) ≤ ε) : TotallyBounded (g '' S) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h _ (half_pos hε)
  obtain ⟨s,hs,hfin,hs'⟩ := Metric.finite_approx_of_totallyBounded hf δ hδ
  obtain ⟨u,hu,hu',hu''⟩ := hfin.exists_subset_finite_image_eq hs
  refine ⟨g '' u,hu'.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs' (mem_image_of_mem f hx))
  rw [← hu''] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact mem_iUnion₂.mpr ⟨_,mem_image_of_mem g hz,Metric.mem_ball.mpr
    ((he x hx z (hu hz) (Metric.mem_ball.mp hxy).le).trans_lt (half_lt_self hε))⟩

theorem tb_lipschitz (hf : TotallyBounded (f '' S)) {C : ℝ} (hc : 0 < C)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ C * dist (f x) (f y)) :
    TotallyBounded (g '' S) :=
  tb_factor hf fun _ he => ⟨_,div_pos he hc,fun x hx y hy hd =>
    (h x hx y hy).trans ((le_div_iff₀' hc).mp hd)⟩

theorem tb_closure {V : Type} [MetricSpace V] [CompleteSpace V] {s : Set V}
    (hs : TotallyBounded s) : IsCompact (closure s) :=
  isCompact_iff_totallyBounded_isComplete.mpr ⟨hs.closure,isClosed_closure.isComplete⟩

theorem tb_function {ι : Type} {V : ι → Type} [∀ i, MetricSpace (V i)]
    [∀ i, CompleteSpace (V i)] {T : X → ∀ i, V i}
    (h : ∀ i, TotallyBounded ((fun x => T x i) '' S)) : TotallyBounded (T '' S) := by
  apply (isCompact_pi_infinite (fun i => tb_closure (h i))).totallyBounded.subset
  rintro _ ⟨x,hx,rfl⟩ i
  exact subset_closure (mem_image_of_mem (fun x => T x i) hx)

theorem tb_pair {Y Z : Type} [MetricSpace Y] [MetricSpace Z] [CompleteSpace Y] [CompleteSpace Z]
    {F : X → Y × Z} (hy : TotallyBounded ((fun x => (F x).1) '' S))
    (hz : TotallyBounded ((fun x => (F x).2) '' S)) : TotallyBounded (F '' S) := by
  apply ((tb_closure hy).prod (tb_closure hz)).totallyBounded.subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨subset_closure (mem_image_of_mem (fun x => (F x).1) hx),
    subset_closure (mem_image_of_mem (fun x => (F x).2) hx)⟩

end QG.Approximation
