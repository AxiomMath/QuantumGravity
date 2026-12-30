import QG.ScalarModel.NullFace

/-! The compact positive neighbourhood at the specified strength and shape. -/

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The radius can be decreased after fixing the exact centre. -/
theorem eventually_prescribed_closedBall (c : Constants) {a : ℝ} (ha : 0 < a)
    {Q : Param → Prop}
    (hQ : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,a) : Param), Q p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), let u := Real.pi*c.G*η^2
      ∃ r > (0 : ℝ), r < u ∧ r < a ∧ ∀ p ∈ closedBall (u,a) r, Q p := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hQ)
  have hsmall : Tendsto (fun η : ℝ => Real.pi*c.G*η^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun η : ℝ => Real.pi*c.G*η^2) := by fun_prop
    simpa [ContinuousWithinAt] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  filter_upwards [self_mem_nhdsWithin, hsmall.eventually
    (Iio_mem_nhds (lt_min (show 0 < δ/2 by positivity) ha))] with η hη hcap
  let u := Real.pi*c.G*η^2
  have hu : 0 < u := mul_pos (mul_pos Real.pi_pos c.gravity) (sq_pos_of_pos hη)
  obtain ⟨huδ,hua⟩ := lt_min_iff.mp (show u < min (δ/2) a from hcap)
  refine ⟨u/2, half_pos hu, half_lt_self hu, (half_lt_self hu).trans hua, ?_⟩
  intro p hp
  have hdist : dist p ((u,a) : Param) ≤ u/2 := mem_closedBall.mp hp
  have hu0 : dist ((u,a) : Param) (0,a) = u := by
    simp [Prod.dist_eq, abs_of_pos hu, max_eq_left hu.le]
  apply hNear
  · calc
      dist p (0,a) ≤ dist p (u,a) + dist ((u,a) : Param) (0,a) := dist_triangle _ _ _
      _ ≤ u/2 + u := add_le_add hdist hu0.le
      _ < δ := by linarith
  · rw [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at hdist
    change 0 < p.1
    linarith only [hu, hdist.1.1]

end QG.Scalar.Measurements.Stations
