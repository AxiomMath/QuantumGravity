import QG.Cutoffs.ProductComparison
import QG.Cutoffs.DampedLimit

/-! The whole comparison survives removal of the degree and wall
cutoffs at a single site. The same number order, square-root
exponent and tolerance work at the limit, in all resolutions. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs.RadialData
open ScalarModel Construction Oscillator QG.Approximation

variable {c : Constants} {p : Plan c} (I : RadialData p)
    {a : Site} {t : WordTest} {x : Outcome (p.H a)} {ε : ℝ}

theorem closedCharge
    (h : ∀ᶠ m in degreeTail a p.series,
      Charge c.quantum (p.coordinates a) t (outcome (I.regulator.law a (some m))) x ε) :
    Charge c.quantum (p.coordinates a) t (outcome (I.regulator.law a none)) x ε := by
  let _ := degreeNonempty a p.series
  have hb : Tendsto (fun m => (I.regulator.law a (some m)).bottom)
      (degreeTail a p.series) (𝓝 (I.regulator.law a none).bottom) := I.degree.bottoms a
  refine ⟨le_of_tendsto ((hb.sub_const x.bottom).abs)
    (h.mono fun _ hi => hi.bottom),?_,?_,?_⟩
  · exact h.exists.choose_spec.products.nonneg
  · intro B u hu hb
    obtain ⟨w,z,hw⟩ := productSlots I.regulator a B u
    apply fixedProductComparison
      (h.mono fun _ hi => hi.products.ground B u hu hb)
      ((I.finiteRuns.eventual a).mono fun m hm => hw (some m) _ _ hm)
      ((I.finiteGraphs a t.m).mono fun _ hm => hm _ w z)
      (hw none _ _ (I.atSite a).1) (I.graph a t.m w z)
    exact ((I.imageLimit a t.m w (isCompact_singleton (x := z))).2).tendsto_at rfl
  intro B u hu hb v
  let β : Decay := ⟨t.α,t.pos⟩
  obtain ⟨w,z,hw⟩ := productSlots I.regulator a B u
  have hr := h.mono fun _ hi => hi.products.regular B u hu hb v
  rw [regularizer_eq_root] at hr ⊢
  apply fixedProductComparison hr
    ((I.smoothTail a β v).mono fun m hm => hw (some m) _ _ hm)
    ((evenTail a p.series).mono fun m hm => I.visits.dampedGraph a hm m.2 β t.m _ w z v)
    (hw none _ _ (I.smoothedRuns a β v)) (I.dampedGraph a β t.m _ w z v)
  exact ((I.dampedStrong a β t.m v w (isCompact_singleton (x := z))).2).tendsto_at rfl

end QG.Cutoffs.RadialData
