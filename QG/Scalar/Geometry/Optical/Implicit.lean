import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Analytic fixed points of the two normalized equations.
At the base parameter both right sides are constant in the unknown. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

structure Branch (op : X × V → V) (g : X → V) (x : X) : Prop where
  analytic : AnalyticAt ℝ g x
  fixed : g x = op (x,g x)
  unique : ∀ᶠ q in 𝓝 (x,g x), q.2 = op q → g q.1 = q.2

theorem analytic_fixed {op : X × V → V} {x : X} {z : V}
    (ha : AnalyticAt ℝ op (x,z)) (hc : ∀ v, op (x,v) = z) :
    ∃ g : X → V, g x = z ∧ AnalyticAt ℝ g x ∧ ∀ᶠ y in 𝓝 x, Branch op g y := by
  let F (p : X × V) := p.2 - op p
  have hF : ContDiffAt ℝ ω F (x,z) := (analyticAt_snd.fun_sub ha).contDiffAt
  have h0 : F (x,z) = 0 := sub_eq_zero.mpr (hc z).symm
  have hd : HasFDerivAt (fun v => (x,v)) (ContinuousLinearMap.inr ℝ X V) z :=
    (hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hi : (fderiv ℝ F (x,z) ∘L ContinuousLinearMap.inr ℝ X V).IsInvertible := by
    have hD := ((hF.differentiableAt (by simp)).hasFDerivAt.comp z hd)
    have hD' : HasFDerivAt (F ∘ fun v => (x,v)) (ContinuousLinearMap.id ℝ V) z := by
      simpa only [Function.comp_def,F,hc,id_eq] using
        (hasFDerivAt_id (𝕜 := ℝ) z).sub_const z
    exact ⟨ContinuousLinearEquiv.refl ℝ V,hD'.unique hD⟩
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hF.implicitFunction hn hi
  have hg : g x = z := hF.implicitFunction_apply_self hn hi
  have hg' : AnalyticAt ℝ g x := (hF.contDiffAt_implicitFunction hn hi).analyticAt
  have hu : ∀ᶠ p in 𝓝 (x,z), p.2 = op p ↔ g p.1 = p.2 := by
    simpa only [h0,F,sub_eq_zero] using hF.eventually_apply_eq_iff_implicitFunction hn hi
  have ht : Tendsto (fun y => (y,g y)) (𝓝 x) (𝓝 (x,z)) :=
    hg ▸ (continuousAt_id.prodMk hg'.continuousAt).tendsto
  refine ⟨g,hg,hg',?_⟩
  filter_upwards [hg'.eventually_analyticAt,ht.eventually hu,
    ht.eventually (eventually_eventually_nhds.mpr hu)] with y hy hf hy'
  exact ⟨hy,hf.mpr rfl,hy'.mono fun _ h => h.mp⟩

omit [CompleteSpace X] [CompleteSpace V] in
/-- Continue a known continuous family of solutions from one point
of agreement. No closeness assumption on that family is needed. -/
theorem Branch.continue {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {op : X × V → V} {g : X → V} {x : T → X} {v : T → V}
    (h : ∀ t, Branch op g (x t)) (hx : Continuous x) (hv : Continuous v)
    (hf : ∀ t, v t = op (x t,v t)) (h0 : ∃ t, g (x t) = v t) :
    ∀ t, g (x t) = v t := by
  have hg : Continuous (fun t => g (x t)) := continuous_iff_continuousAt.mpr fun t =>
    (h t).analytic.continuousAt.comp hx.continuousAt
  have hC : IsClopen {t | g (x t) = v t} := by
    refine ⟨isClosed_eq hg hv,isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    have hu := (h t).unique
    rw [show g (x t) = v t from ht] at hu
    filter_upwards [(hx.prodMk hv).continuousAt.eventually hu] with a ha
    exact ha (hf a)
  intro t
  exact (Set.eq_univ_iff_forall.mp (hC.eq_univ h0)) t

end QG.Scalar.Geometry.Optical
