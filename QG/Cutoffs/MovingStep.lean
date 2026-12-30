import QG.Cutoffs.MovingField

/-! A single step of the graph limit with both the date and the
Schwartz label moving. The limiting energies use the true subtraction. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Spectral Recognition

variable {c : Constants} {r : Regulator c} {a : Site} {n : ℕ}
    {ι : Type} {f : Filter ι}

structure RawConvergence (r : Regulator c) (a : Site) : Prop where
  strong : ∀ v, Tendsto (fun m => resolvent (r.law a (some m)) v) (degreeTail a r.series)
    (𝓝 (resolvent (r.law a none) v))
  bottom : Tendsto (fun m => (r.law a (some m)).bottom) (degreeTail a r.series)
    (𝓝 (r.law a none).bottom)

theorem RawConvergence.step [f.NeBot] (h : RawConvergence r a) (b : Mark n)
    {m : ι → ℕ × Wall} (hm : Tendsto m f (degreeTail a r.series))
    {K : Set (Sample n)} (hK : IsCompact K) {z : ι → K} {z₀ : K} (hz : Tendsto z f (𝓝 z₀))
    {x y : ι → (r.H a).E} {v w : (r.H a).E} {C : ℝ}
    (hx : Tendsto x f (𝓝 v)) (hy : Tendsto y f (𝓝 w))
    (hC : ∀ᶠ i in f, (Oscillator.number c.quantum (r.coordinates a)).graphBound 1 (x i) C)
    (hg : ∀ᶠ i in f, Graph (action (r.law a (some (m i))).dyn (z i) b) (x i) (y i)) :
    Graph (action (r.law a none).dyn z₀ b) v w := by
  let A := fun i : ι => r.law a (some (m i))
  let B := r.law a none
  have hr (t : (r.H a).E) : Tendsto (fun i => resolvent (A i) t) f (𝓝 (resolvent B t)) :=
    (h.strong t).comp hm
  have hb : Tendsto (fun i => (A i).bottom) f (𝓝 B.bottom) := h.bottom.comp hm
  have hp : Tendsto (fun i => (z i).val) f (𝓝 z₀.val) :=
    (continuous_subtype_val.tendsto z₀).comp hz
  have hl (j : Fin n) : Tendsto (fun i => labelAt (z i) j) f (𝓝 (labelAt z₀ j)) := by
    have hc : Continuous (fun x : Sample n => labelAt x j) := by unfold labelAt; fun_prop
    exact (hc.tendsto z₀.val).comp hp
  cases b with
  | energy => exact shiftedGraphLimit hr hb hg hx hy
  | heat j =>
    apply (everywhereGraph _).mpr
    have ht := boundedContinuousMoving (subtractedStrong B hr hb) hK
      (f := fun p => flightFactor (p.1 j).2.2 c.hbar (p.2 j))
      (by unfold Function.uncurry flightFactor; fun_prop) zero_le_one
      (fun p _ => flightBound (p.1 j).2.2 c.hbar (p.2 j)) hz hx
    exact tendsto_nhds_unique (ht.congr' (hg.mono fun _ hi => (everywhereGraph _).mp hi)) hy
  | disp j =>
    simp only [action,everywhereGraph,siteDisp] at hg ⊢
    have ht := ((Oscillator.continuous_disp c.quantum (r.basis a) (r.coordinates a)).tendsto
      _).comp ((hl j).prodMk_nhds hx)
    exact tendsto_nhds_unique (ht.congr' hg) hy
  | gen j =>
    simp only [action,siteField] at hg ⊢
    exact movingField c.quantum (r.basis a) (r.coordinates a) (hl j) hx hy hC hg
  | dir j =>
    simp only [action,siteField] at hg ⊢
    have hd : Continuous fun z : Sample n => (z.1 j).2.1 := by fun_prop
    exact movingField c.quantum (r.basis a) (r.coordinates a) ((hd.tendsto _).comp hp) hx hy hC hg

end QG.Cutoffs
