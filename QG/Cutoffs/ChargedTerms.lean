import QG.Cutoffs.DerivativeSize
import QG.Cutoffs.LevelGraphs

/-! Read charges on the values determined by the actual successive
domains. Finite sums cover all derivative orders and energy insertions. -/

noncomputable section
namespace QG.Cutoffs.RadialData
open ScalarModel Construction Oscillator
open QG.Approximation hiding Pattern

variable {c : Constants} {p : Plan c} (I : RadialData p)
    {a : Site} {l l' : Level} {n : ℕ} {v : WordTest} {ε : ℝ} {z : Sample n}
    (hl : allowedAt p.series.threshold a l) (hl' : allowedAt p.series.threshold a l')
    (hc : Charge c.quantum (p.coordinates a) v (outcome (I.regulator.law a l))
      (outcome (I.regulator.law a l')) ε)
    (hz : sampleSize c.hbar z ≤ v.R)

include hl hl' hc hz

theorem chargeTerms (L : Terms n) (hk : ∀ t ∈ L, t.2.length ≤ v.k) :
    let x := combine (I.atLevel a l) L z
    let y := combine (I.atLevel a l') L z
    let T := numberPower I.regulator a v.m
    let δ := coefficientSum L * ε
    dist x y ≤ δ ∧ ∃ u w, Graph T x u ∧ Graph T y w ∧ dist u w ≤ δ := by
  obtain ⟨Y,hy⟩ := I.levelImages hl v.m
  obtain ⟨Y',hy'⟩ := I.levelImages hl' v.m
  have h (t : ℂ × Mixed n) (ht : t ∈ L) :
      dist (I.atLevel a l n t.2 z) (I.atLevel a l' n t.2 z) ≤ ε ∧
      dist (Y n t.2 z) (Y' n t.2 z) ≤ ε := by
    have htest := hc.products.ground (p.basis a) _ (by rw [List.length_map]; exact hk t ht)
      (sample_bounded _ hz t.2)
    exact readProductCost htest (computedAtSite _ _ _ (I.runsAt hl) t.2 z)
      (computedAtSite _ _ _ (I.runsAt hl') t.2 z) (hy _ _ _) (hy' _ _ _)
  exact ⟨sumTermsCost (fun w => I.atLevel a l n w z) (fun w => I.atLevel a l' n w z) L
      (fun t ht => (h t ht).1),_,_,
    combineImages L z (fun w => hy n w z),combineImages L z (fun w => hy' n w z),
    sumTermsCost (fun w => Y n w z) (fun w => Y' n w z) L (fun t ht => (h t ht).2)⟩

theorem chargeAfter (w : Pattern n) (d : List (Fin n)) (hk : w.length + d.length ≤ v.k) :
    let T := numberPower I.regulator a v.m
    let B := rootInput c.quantum (p.coordinates a) v.α
    ∃ X Y, After (I.regulator.law a l).dyn T B w d z X ∧
      After (I.regulator.law a l').dyn T B w d z Y ∧
      dist X Y ≤ coefficientSum (derivatives c.hbar w d) * ε := by
  let β : Decay := ⟨v.α,v.pos⟩
  obtain ⟨X,Y,hx,hy⟩ := I.levelDamped hl v.m β
  obtain ⟨X',Y',hx',hy'⟩ := I.levelDamped hl' v.m β
  refine ⟨_,_,afterOfRuns hx (oscillatorHalfStep _) hy w d z,
    afterOfRuns hx' (oscillatorHalfStep _) hy' w d z,?_⟩
  apply sumTermsCost (fun u => Y n u z) (fun u => Y' n u z) (derivatives c.hbar w d)
  intro t ht
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hc.products.nonneg
  intro u
  rw [sub_apply,← dist_eq_norm]
  have htest := hc.products.regular (p.basis a) _
    (by rw [List.length_map]; exact (derivativeLength ht).trans hk) (sample_bounded _ hz t.2) u
  rw [regularizer_eq_root] at htest
  exact (readProductCost htest (computedAtSite _ _ _ (hx u) t.2 z)
    (computedAtSite _ _ _ (hx' u) t.2 z) (hy _ _ _ u) (hy' _ _ _ u)).2

end QG.Cutoffs.RadialData
