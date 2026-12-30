import QG.Approximation.Symbols.Filtered

/-! The four channel evaluations are jointly continuous in their labels and observation frequencies. On compact sets the joint high-scale limit gives convergence in the table norm. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {g s a b : ℕ}

theorem analyze_eval {X : Type} [TopologicalSpace X] {f : X → Test} {k : X → Space3}
    (hf : Continuous f) (hk : Continuous k) : Continuous (fun x => analyze (f x) (k x)) :=
  (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℂ).continuous.comp
    analyze.continuous).comp hf).eval hk

theorem channel_continuous {X : Type} [TopologicalSpace X] (a : SourceTensor)
    {v : X → Label} {k : X → Space3} (h : Continuous v) (hk : Continuous k) :
    Continuous (fun x => channel a (v x) (k x)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  cases a
  · exact analyze_eval ((component (some (i,j))).continuous.comp h.fst) hk
  · exact analyze_eval ((component (some (i,j))).continuous.comp h.snd) hk
  · exact analyze_eval h.snd.snd hk
  · exact analyze_eval h.fst.snd hk

def tuned (D : Direction) (A K : ℕ) (R : ℝ) (p : Columns g s) (a' : SourceTensor)
    (i : Slot g s) (x : Box a b × Space3) :=
  modified A K R a' (Slot.read D p x.1 i) x.2

set_option maxHeartbeats 500000 in
theorem tuned_continuous (D : Direction) (A K : ℕ) (R : ℝ) (p : Columns g s)
    (j : SourceTensor) (i : Slot g s) : Continuous (tuned (a := a) (b := b) D A K R p j i) := by
  have h := (Slot.read_continuous (a := a) (b := b) D i).comp
    (continuous_const (y := p) |>.prodMk (continuous_fst (Y := Space3)))
  simp only [Function.comp_def] at h
  have hr : Continuous fun x : Box a b × Space3 => R^K * (-‖x.2‖^2)^A := by fun_prop
  have hk : Continuous fun x : Box a b × Space3 => R • x.2 := by fun_prop
  unfold tuned modified
  exact hr.smul (channel_continuous j h hk)

theorem compact_limit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → C(X,ℂ)} {f : C(X,ℂ)}
    (h : ∀ x, Tendsto (fun u : ℝ × X => F u.1 u.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto F atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly,
    ← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,Metric.tendstoLocallyUniformly_iff]
  intro ε he x
  have hd := ((f.continuous.tendsto x).comp (tendsto_snd (f := atTop (α := ℝ)))).dist (h x)
  rw [dist_self] at hd
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (hd (gt_mem_nhds he))
  exact ⟨t,ht,mem_of_superset hs fun R hR y hy => hst (a := (R,y)) ⟨hR,hy⟩⟩

end QG.Approximation
