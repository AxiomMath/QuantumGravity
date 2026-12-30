import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular

noncomputable section

open Filter Set Metric
open scoped BoundedContinuousFunction ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_metric_rate {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set (Param × ℝ)} (hK : IsCompact K)
    (hSub : K ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ) :
    ∃ C ≥ (1:ℝ), ∃ f : Param → ℝ → Space3 →ᵇ ℝ,
    ∀ θ t, (θ,t) ∈ K →
    DifferentiableAt ℝ (f θ) t ∧ ‖deriv (f θ) t‖ ≤ C ∧
    (e.lift (e.flow (energyData c (B.z θ)) t)).1.1 = ⇑(f θ t) := by
  let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ
  have hU : IsOpen U := (B.opened.inter (isOpen_lt continuous_const continuous_fst)).prod isOpen_Ioo
  obtain ⟨hBall, hJoint⟩ := flight_frame_regular B
  let y (q : Param × ℝ) := e.flow (energyData c (B.z q.1)) q.2
  let w (q : Param × ℝ) := coordinates 2 (y q)
  let L := (scalarDerivativeBCF [] (by simp)).comp (slot (false,none))
  let F (q : Param × ℝ) : Space3 →ᵇ ℝ := L (E.w (w q))
  have hSmooth (q : Param × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 1 F q := by
    have hy := (hBall q hq).1
    have hwBall : w q ∈ Metric.ball 0 E.radius :=
      reading_coordinates_ball E ⟨hy.1, hy.2.trans_le hRadius⟩
    have hw : ContDiffAt ℝ 1 w q :=
      ((hJoint 2).contDiffAt (hU.mem_nhds hq)).of_le (by simp)
    have hGraph : ContDiffAt ℝ 1 E.w (w q) :=
      (E.graph_analytic _ hwBall).contDiffAt
    exact L.contDiff.contDiffAt.comp q (hGraph.comp q hw)
  let v : Param × ℝ := (0,1)
  have hContinuous : ContinuousOn (fun q => fderiv ℝ F q v) K := by
    intro q hq
    have hRateSmooth : ContDiffAt ℝ 0 (fun p => fderiv ℝ F p v) q :=
      ((hSmooth q (hSub hq)).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const
    exact hRateSmooth.continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hContinuous
  refine ⟨max 1 D, le_max_left _ _, fun θ t => F (θ,t), ?_⟩
  intro θ t ht
  have hLine : HasDerivAt (fun s : ℝ => (θ,s)) v t :=
    (hasDerivAt_const t θ).prodMk (hasDerivAt_id' t)
  have hDiff := (hSmooth (θ,t) (hSub ht)).differentiableAt (by simp)
  have hRate : HasDerivAt (fun s => F (θ,s)) (fderiv ℝ F (θ,t) v) t :=
    hDiff.hasFDerivAt.comp_hasDerivAt t hLine
  refine ⟨hRate.differentiableAt, ?_, ?_⟩
  · rw [hRate.deriv]
    exact (hD (θ,t) ht).trans (le_max_right _ _)
  · rw [hLift]
    rfl

end QG.Scalar.Fields
