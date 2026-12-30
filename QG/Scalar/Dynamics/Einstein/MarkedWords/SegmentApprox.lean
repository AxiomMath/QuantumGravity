import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedExpansion

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Recognition
open private orbit_graph from QG.Boson.Propagation
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private marked_wait_stone marked_wait_as_stone from QG.Scalar.Fields.Operators.MarkedWaitDuhamel

set_option autoImplicit false

/-- The strict endpoint estimate leaves enough room to start an exact
comparison orbit in the dense physical energy domain. -/
theorem SegmentDefect.of_lt {c : Constants} {x : Realized c} {L t δ : ℝ}
    {u v : x.H.E} (h : ‖x.wait (L*t) u - v‖ < δ) : SegmentDefect x L t u v δ := by
  let ε := (δ - ‖x.wait (L*t) u - v‖) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  have hDense : Dense (x.D.energy.operator.domain : Set x.H.E) :=
    (x.D.energy.real id measurable_id).dense_domain
  obtain ⟨u', hBall, hu'⟩ := Metric.dense_iff.mp hDense u ε hε
  have hNear : ‖u' - u‖ < ε := by
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hBall
  let a := x.D.energy.operator ⟨u', hu'⟩
  have ha : Graph x.D.energy.operator u' a := ⟨hu', rfl⟩
  refine ⟨fun s => x.wait (L*s) u',
    fun s => (-Complex.I * (L / c.hbar : ℝ)) • x.wait (L*s) a,
    fun s => x.wait (L*s) a, 0, ?_, ?_⟩
  · intro s _
    refine ⟨marked_wait_orbit_derivative x ha L s, ?_, ?_⟩
    · simpa only [← marked_wait_as_stone x (L*s)] using
        (orbit_graph (marked_wait_stone x) (response_stone_group (marked_wait_stone x))
        ha (-(L*s) / c.hbar)).2
    · simp only [neg_mul, neg_smul, neg_add_cancel, norm_zero, le_refl]
  · simp only [mul_zero, marked_wait_zero, add_zero]
    have hEnd := norm_sub_le_norm_sub_add_norm_sub (x.wait (L*t) u') (x.wait (L*t) u) v
    rw [← map_sub, LinearIsometryEquiv.norm_map] at hEnd
    rw [norm_sub_rev u u']
    dsimp only [ε] at hNear
    linarith

end QG.Scalar.Dynamics.Einstein
