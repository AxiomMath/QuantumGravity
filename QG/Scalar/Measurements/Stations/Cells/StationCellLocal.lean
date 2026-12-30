import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import QG.Scalar.Measurements.Stations.Cells.StationCellLift

/-! Extending a local composition with a radial coordinate to continuous maps on the whole cell. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Near a point where the joint function is analytic, its radial composition agrees locally
with a family of continuous functions that depends analytically on the parameter. -/
theorem stationCellLocal {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MetricSpace X] [CompactSpace X] {f : P × ℝ → ℝ} {p : P} (r : X → ℝ) (hr : Continuous r)
    (x : X) (hf : AnalyticAt ℝ f (p, r x)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ F : P → C(X, ℝ), AnalyticAt ℝ F p ∧
      ∀ᶠ q in 𝓝 p, ∀ y ∈ U, F q y = f (q, r y) := by
  obtain ⟨A, hA, hEval⟩ := stationCellLift (X := X) hf
  have hBoth : {g : C(X, P × ℝ) |
      AnalyticAt ℝ A g ∧ ∀ y : X, A g y = f ((p, r x) + g y)} ∈ 𝓝 (0 : C(X, P × ℝ)) :=
    hA.eventually_analyticAt.and hEval
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hBoth
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have hdε : d < ε := half_lt_self hε

  let t : X → ℝ := fun y => r y - r x
  have ht : Continuous t := hr.sub continuous_const
  let c : X → ℝ := fun y => max (-d) (min d (t y))
  have hc : Continuous c := continuous_const.max (continuous_const.min ht)
  let b : C(X, P × ℝ) := ⟨fun y => (0, c y), continuous_const.prodMk hc⟩
  let L : P →L[ℝ] C(X, P × ℝ) :=
    (ContinuousLinearMap.const ℝ (M := P × ℝ) X).comp (ContinuousLinearMap.inl ℝ P ℝ)
  let G : P → C(X, P × ℝ) := fun q => L (q - p) + b
  have hG_apply (q : P) (y : X) : G q y = (q - p, c y) := by
    change (q - p, (0 : ℝ)) + ((0 : P), c y) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hSub : AnalyticAt ℝ (fun q : P => q - p) p :=
    ((ContinuousLinearMap.id ℝ P).analyticAt p).sub analyticAt_const
  have hLin : AnalyticAt ℝ (fun q : P => L (q - p)) p :=
    (L.analyticAt (p - p)).comp (f := fun q : P => q - p) hSub
  have hG : AnalyticAt ℝ G p := hLin.add analyticAt_const
  have hNear (q : P) (hq : ‖q - p‖ ≤ d) :
      G q ∈ Metric.ball (0 : C(X, P × ℝ)) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    refine ((ContinuousMap.norm_le (G q) hd.le).mpr ?_).trans_lt hdε
    intro y
    rw [hG_apply, Prod.norm_def, max_le_iff]
    refine ⟨hq, ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_le_self hd.le) (min_le_left _ _)⟩
  have hpNear : G p ∈ Metric.ball (0 : C(X, P × ℝ)) ε :=
    hNear p (by simpa only [sub_self, norm_zero] using hd.le)
  have hF : AnalyticAt ℝ (fun q => A (G q)) p := (hBall hpNear).1.comp hG

  let U : Set X := {y | |t y| < d}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp ht) continuous_const
  have hxU : x ∈ U := by simpa [U, t] using hd
  refine ⟨U, hU, hxU, fun q => A (G q), hF, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p hd] with q hq
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have hy' : -d < t y ∧ t y < d := abs_lt.mp hy
  have hcEq : c y = t y := by
    dsimp only [c]
    rw [min_eq_right hy'.2.le, max_eq_right hy'.1.le]
  rw [(hBall (hNear q hq.le)).2 y, hG_apply, hcEq]
  change f (p + (q - p), r x + (r y - r x)) = f (q, r y)
  rw [add_comm p, sub_add_cancel, add_comm (r x), sub_add_cancel]

end QG.Scalar.Measurements.Stations
