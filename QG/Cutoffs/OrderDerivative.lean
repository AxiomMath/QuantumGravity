import QG.Cutoffs.GraphDerivative
import QG.Cutoffs.BoxOutputs
import QG.Cutoffs.CompactInput

/-! Differentiation at any real increment after applying the number power, including the
two operators in `sp:I:ct:comparison`. -/

noncomputable section
open Filter InnerProductSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

theorem rankDerivative {H : Hilbert} {s : ℝ} {f : ℝ → H.E} {v : H.E}
    (h : HasDerivAt f v s) (x : H.E) :
    HasDerivAt (fun t => rankOne ℂ (f t) x) (rankOne ℂ v x) s := by
  let R : H.E →L[ℂ] Op H := (rankOne ℂ).flip x
  simpa only [R,Function.comp_def] using! (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h

variable {c : Constants} {p : Plan c} {n k : ℕ}

namespace Visits

variable (V : Visits p) (a : Site) {l : ℕ} (he : Even l) (t : Wall)
    (i : Fin n) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (s : ℝ)

include he in
theorem imageDerivative (k : ℕ) :
    HasDerivAt (fun u => combine (V.images k a (l,t)) (derivatives c.hbar w d) (along z i u))
      (combine (V.images k a (l,t)) (derivatives c.hbar w (i::d)) (along z i s)) s :=
  (V.runs a l he t).graphDerivative (oscillatorHalfStep _) (numberOp_closed _ _ _)
    (fun v => (V.number a l he t k n v).2)
    (fun v _ _ => (V.number a l he t k n v).1.continuousOn) i _ z s

include he in
theorem exponentialDerivative (β : Decay) (k : ℕ) :
    HasDerivAt (fun u => combineOp (V.damped a (l,t) β k) (derivatives c.hbar w d) (along z i u))
      (combineOp (V.damped a (l,t) β k) (derivatives c.hbar w (i::d)) (along z i s)) s :=
  operatorDerivative (V.dampedRuns a he t β) (oscillatorHalfStep _) (numberOp_closed _ _ _)
    (V.dampedGraph a he t β k n) (V.dampedContinuous a he t β k) i w d z s

end Visits

namespace FiniteData

variable (I : FiniteData p) (a : Site)
    (i : Fin n) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (s : ℝ)

theorem imageDerivative (G : FiniteBlocks I.visits (I.visits.images k)) :
    let Y := (I.number G).blocks.limit a
    HasDerivAt (fun u => combine Y (derivatives c.hbar w d) (along z i u))
      (combine Y (derivatives c.hbar w (i::d)) (along z i s)) s := by
  let E := I.number G
  refine (I.site a).2.2.1.graphDerivative (oscillatorHalfStep _)
    (numberOp_closed c.quantum (p.coordinates a) k) ?_ ?_ i _ z s
  · intro v y
    simpa using! E.limitGraph a [(1,v)] y
  · intro v K hK
    have heq : combine (E.blocks.limit a) [(1,v)] = E.blocks.limit a n v := by
      funext y
      simp
    rw [← heq]
    exact E.continuous hK a [(1,v)]

theorem exponentialDerivative (G : RootTests I.visits k) (β : Decay) :
    HasDerivAt (fun u => combineOp (G.limit β a) (derivatives c.hbar w d) (along z i u))
      (combineOp (G.limit β a) (derivatives c.hbar w (i::d)) (along z i s)) s :=
  operatorDerivative (I.smoothedRuns G β a) (oscillatorHalfStep _)
    (numberOp_closed _ _ _) (G.graph β a n) (G.continuous β a) i w d z s

end FiniteData
end QG.Cutoffs
