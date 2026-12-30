import QG.Approximation.FiniteNets.Grades

/-! A compactness criterion used with the true graph estimates. A stronger bounded graph ball makes a family equicontinuous in the ambient norm. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

theorem small_union_image {X Y I : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : Set I} {S : Set X} {f : I → X → Y} (hs : TotallyBounded S)
    (ht : ∀ x ∈ S, TotallyBounded ((fun i => f i x) '' K))
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ →
      ∀ i ∈ K, dist (f i x) (f i y) ≤ ε) :
    TotallyBounded {z | ∃ i ∈ K, ∃ x ∈ S, f i x = z} := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hu _ (half_pos hε)
  obtain ⟨s,hs,hf,hg⟩ := Metric.finite_approx_of_totallyBounded hs δ hδ
  have hb : TotallyBounded (⋃ y ∈ s, (fun i => f i y) '' K) :=
    (totallyBounded_biUnion hf).mpr (fun y hy => ht y (hs hy))
  obtain ⟨t,hf',ht'⟩ := Metric.totallyBounded_iff.mp hb _ (half_pos hε)
  refine ⟨t,hf',?_⟩
  rintro _ ⟨i,hi,x,hx,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hg hx)
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (ht' (mem_iUnion₂.mpr ⟨y,hy,mem_image_of_mem
    (fun a => f a y) hi⟩))
  refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
  exact (dist_triangle _ (f i y) _).trans_lt ((add_lt_add_of_le_of_lt
    (h x hx y (hs hy) (Metric.mem_ball.mp hxy).le i hi) (Metric.mem_ball.mp hyz)).trans_eq
    (add_halves _))

variable {H : Hilbert} {E : Spectrum H} {p : ℕ} {R C : ℝ}

def graphBall (E : Spectrum H) (p : ℕ) (R : ℝ) := {x ∈ regularSet E | grade E p x ≤ R}

theorem grade_uniform (hp : E.nonnegative) (hR : 0 ≤ R) (hC : 0 < C) (p : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ graphBall E (2*p) R, ∀ y ∈ graphBall E (2*p) R,
      dist x y ≤ δ → C * grade E p (x-y) ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := grade_accuracy hp hR (div_pos hε hC) p
  exact ⟨δ,hδ,fun x hx y hy hd =>
    (le_div_iff₀' hC).mp (h x y hx.1 hy.1 hx.2 hy.2 hd)⟩

theorem compact_action {I : Type} {K : Set I} {S : Set H.E} {f : I → H.E → H.E}
    (hp : E.nonnegative) (hR : 0 ≤ R) (hC : 0 < C) (hS : S ⊆ graphBall E (2*p) R)
    (hs : TotallyBounded S) (ht : ∀ x ∈ S, TotallyBounded ((fun i => f i x) '' K))
    (hu : ∀ i ∈ K, ∀ x y, x ∈ regularSet E → y ∈ regularSet E →
      dist (f i x) (f i y) ≤ C * grade E p (x-y)) :
    TotallyBounded {z | ∃ i ∈ K, ∃ x ∈ S, f i x = z} := by
  apply small_union_image hs ht
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := grade_uniform hp hR hC p hε
  exact ⟨δ,hδ,fun x hx y hy hd i hi => (hu i hi _ _ (hS hx).1 (hS hy).1).trans
    (h x (hS hx) y (hS hy) hd)⟩

end QG.Approximation
