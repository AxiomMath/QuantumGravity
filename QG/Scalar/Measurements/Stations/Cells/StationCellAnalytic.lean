import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Analyticity in the cell parameters of derivatives in the width coordinate. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The width derivatives at zero of a jointly analytic function are analytic in the
remaining parameters. -/
theorem stationCellAnalytic {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {f : P × ℝ → ℝ} (hf : ∀ p ∈ U, AnalyticAt ℝ f (p, 0)) (n : ℕ) :
    AnalyticOnNhd ℝ (fun p => iteratedDeriv n (fun t => f (p, t)) 0) U := by
  induction n generalizing f with
  | zero =>
    intro p hp
    have hSlice : AnalyticAt ℝ (fun q : P => (q, (0 : ℝ))) p :=
      analyticAt_id.prod analyticAt_const
    simp only [iteratedDeriv_zero]
    exact (hf p hp).fun_comp (f := fun q : P => (q, (0 : ℝ))) hSlice
  | succ n ih =>
    let g (z : P × ℝ) := fderiv ℝ f z ((0 : P), (1 : ℝ))
    have hg (p : P) (hp : p ∈ U) : AnalyticAt ℝ g (p, 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))).analyticAt _).comp (hf p hp).fderiv
    have hJet (p : P) (hp : AnalyticAt ℝ f (p, 0)) :
        iteratedDeriv (n + 1) (fun t => f (p, t)) 0 = iteratedDeriv n (fun t => g (p, t)) 0 := by
      rw [iteratedDeriv_succ']
      apply EventuallyEq.iteratedDeriv_eq
      have hLine : ContinuousAt (fun t : ℝ => (p, t)) 0 :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hLine.tendsto.eventually hp.eventually_analyticAt] with t ht
      have hDeriv : HasDerivAt (fun s : ℝ => (p, s)) (0, 1) t :=
        (hasDerivAt_const t p).prodMk (hasDerivAt_id' t)
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hDeriv).deriv
    intro p hp
    have hSlice : ContinuousAt (fun q : P => (q, (0 : ℝ))) p :=
      continuousAt_id.prodMk continuousAt_const
    apply (ih hg p hp).congr
    filter_upwards [hSlice.tendsto.eventually (hf p hp).eventually_analyticAt] with q hq
    exact (hJet q hq).symm

end QG.Scalar.Measurements.Stations
