import QG.Approximation.GramKernels.ProbeLimit
import QG.Approximation.GramKernels.MovingLabels

/-! Pairing convergence for moving labels on the full rectangular filter, uniform in both shape parameters. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel


variable {α : Type} {U : Ultrafilter α} {h : ℝ} {P : WeightedAxes}
    {K : Set Label} {j k : ℕ} {L : LabelLists} {ε : ℝ}

abbrev BoxSite (j : ℕ) := Counts × Box j j

def depth (a : BoxSite j) := min a.1.g a.1.s

abbrev localFrame (P : WeightedAxes) (a : BoxSite j) := P.basis (a.1.box a.2)

def localForm (P : WeightedAxes) (h : ℝ) (a : BoxSite j) := siteForm h (localFrame P a)

variable {p : α → BoxSite j} {x y : α → Slice} {u v : SliceL2}

theorem moving_projection (P : WeightedAxes) (hp : Tendsto (depth ∘ p) U atTop)
    (hx : Tendsto (fun i => inL2 (x i)) U (𝓝 u)) :
    Tendsto (fun i => inL2 (reconstruct (localFrame P (p i)) (x i))) U (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  have hc := Metric.tendsto_nhds.mp hx _ he
  obtain ⟨t,ht⟩ := hc.exists
  obtain ⟨N,hN⟩ := P.direction.action.compactL2 P.modes P.split j j {x t}
    isCompact_singleton _ he
  filter_upwards [hp.eventually (eventually_ge_atTop N),hc] with i hi hi'
  let B := localFrame P (p i)
  have hb : N ≤ (p i).1.g ∧ N ≤ (p i).1.s := le_min_iff.mp hi
  have ha : dist (inL2 (x t)) (inL2 (reconstruct B (x t))) < ε/4 := by
    rw [dist_eq_norm_sub,← map_sub]
    exact hN _ _ hb.1 hb.2 (p i).2 (x t) rfl
  have hm := best_approximation B (x i) (reconstruct B (x t)) (reconstruct_mem B (x t))
  rw [map_sub,map_sub,← dist_eq_norm_sub,← dist_eq_norm_sub] at hm
  change dist (inL2 (reconstruct B (x i))) u < ε
  apply lt_of_le_of_lt (dist_triangle _ (inL2 (x i)) _)
  rw [dist_comm _ (inL2 (x i))]
  have h₁ := dist_triangle (inL2 (x i)) (inL2 (x t)) (inL2 (reconstruct B (x t)))
  have h₂ := dist_triangle_right (inL2 (x i)) (inL2 (x t)) u
  linarith

theorem moving_inner (P : WeightedAxes) (hp : Tendsto (depth ∘ p) U atTop)
    (hx : Tendsto (fun i => inL2 (x i)) U (𝓝 u))
    (hy : Tendsto (fun i => inL2 (y i)) U (𝓝 v)) :
    Tendsto (fun i => ⟪projector (localFrame P (p i)) (x i),
      projector (localFrame P (p i)) (y i)⟫_ℝ) U (𝓝 ⟪u,v⟫_ℝ) := by
  change Tendsto (fun i => ⟪(localFrame P (p i)).project (x i),
    (localFrame P (p i)).project (y i)⟫_ℝ) U _
  simp only [project_inner,flat_eq_inner]
  exact (moving_projection P hp hx).inner hy

theorem moving_form (P : WeightedAxes) (hp : Tendsto (depth ∘ p) U atTop)
    (h : ℝ) {a b : α → Label} (ha : CompactInput U a) (hb : CompactInput U b) :
    Together U (fun i => localForm P h (p i) (a i) (b i)) (fun i => fullForm h (a i) (b i)) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hq (a b : α → Slice) (u v : SliceL2)
      (ha : Tendsto (fun i => inL2 (a i)) U (𝓝 u))
      (hb : Tendsto (fun i => inL2 (b i)) U (𝓝 v)) := moving_inner P hp ha hb
  have h₁ := hq (fun i => (a i).1) (fun i => (b i).1) x.1 y.1 hx.fst_nhds hy.fst_nhds
  have h₂ := hq (fun i => (a i).2) (fun i => (b i).2) x.2 y.2 hx.snd_nhds hy.snd_nhds
  have h₃ := hq (fun i => (a i).1) (fun i => (b i).2) x.1 y.2 hx.fst_nhds hy.snd_nhds
  have h₄ := hq (fun i => (a i).2) (fun i => (b i).1) x.2 y.1 hx.snd_nhds hy.fst_nhds
  refine ⟨extendedForm h x y,?_,?_⟩
  · simp only [localForm,siteForm,qForm_eq,extendedForm]
    exact (((h₁.add h₂).ofReal).add ((h₃.sub h₄).ofReal.const_mul Complex.I)).const_mul _
  have hc := ((extended_cont h).tendsto (x,y)).comp (hx.prodMk_nhds hy)
  exact hc.congr (fun _ => rfl)

end QG.Approximation
