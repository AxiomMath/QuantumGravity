import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Joint analyticity of spatial derivatives evaluated at the moving spatial coordinate. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Taking any number of derivatives in the spatial coordinate preserves joint analyticity. -/
theorem stationCellSpatial {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℝ → ℝ} {x : P × ℝ} (hf : AnalyticAt ℝ f x) (n : ℕ) :
    AnalyticAt ℝ (fun z : P × ℝ => iteratedDeriv n (fun t => f (z.1, t)) z.2) x := by
  induction n generalizing f with
  | zero =>
    simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    let g (z : P × ℝ) := fderiv ℝ f z ((0 : P), (1 : ℝ))
    have hg : AnalyticAt ℝ g x :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : P), (1 : ℝ))).analyticAt _).comp hf.fderiv
    apply (ih hg).congr
    filter_upwards [hf.eventually_analyticAt] with z hz
    rw [iteratedDeriv_succ']
    apply EventuallyEq.iteratedDeriv_eq
    have hLine : ContinuousAt (fun t : ℝ => (z.1, t)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hLine.tendsto.eventually hz.eventually_analyticAt] with t ht
    have hDeriv : HasDerivAt (fun s : ℝ => (z.1, s)) (0, 1) t :=
      (hasDerivAt_const t z.1).prodMk (hasDerivAt_id' t)
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hDeriv).deriv.symm

end QG.Scalar.Measurements.Stations
