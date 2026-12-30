import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A single scale bounds the signed clock and radius before any cut is chosen. -/
theorem stationLowSmall {a ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {K : Param × ℝ → ℝ} {R : Param × QuotientPoint → ℝ}
    (hK : ContinuousAt K ((0,a),0)) (hK₀ : K ((0,a),0) = 0)
    (hR : ContinuousAt R ((0,a),0,0)) (hR₀ : R ((0,a),0,0) = 0) :
    ∃ α > (0:ℝ), α < ε ∧ α < δ ∧ ∀ y ∈ ball ((0,a) : Param) α,
      ∀ b ∈ Ioo 0 α, ∀ p : QuotientPoint, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 →
        |(K (y,p.1+p.2)-K (y,b)) + K (y,b)| < δ ∧ R (y,p) < δ := by
  let θ : Param := (0,a)
  let S (q : Param × QuotientPoint) : ℝ := |K (q.1,q.2.1+q.2.2)|
  have hS : ContinuousAt S (θ,0,0) := by
    have hArg : ContinuousAt
        (fun q : Param × QuotientPoint => (q.1,q.2.1+q.2.2)) (θ,0,0) :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.add continuousAt_snd.snd)
    exact continuous_abs.continuousAt.comp (hK.comp_of_eq hArg (by simp [θ]))
  have hS₀ : S (θ,0,0) = 0 := by simp [S,θ,hK₀]
  have hEvent : ∀ᶠ q in 𝓝 (θ,0,0), S q < δ ∧ R q < δ :=
    (hS.eventually_lt_const (hS₀.symm ▸ hδ)).and
      (hR.eventually_lt_const (hR₀.symm ▸ hδ))
  obtain ⟨r,hr,hLocal⟩ := Metric.mem_nhds_iff.mp hEvent
  let α := min ε (min δ r) / 2
  have hm : 0 < min ε (min δ r) := lt_min hε (lt_min hδ hr)
  have hα : 0 < α := half_pos hm
  have hαm : α < min ε (min δ r) := half_lt_self hm
  have hα' : α < min δ r := hαm.trans_le (min_le_right _ _)
  have hαr : α < r := hα'.trans_le (min_le_right _ _)
  refine ⟨α,hα,hαm.trans_le (min_le_left _ _),hα'.trans_le (min_le_left _ _),?_⟩
  intro y hy b hb p hp₁ hpb hp₂
  have hSum : p.1+p.2 < r := hpb.trans_lt (hb.2.trans hαr)
  have hPoint : (y,p) ∈ ball (θ,((0,0) : QuotientPoint)) r := by
    rw [← ball_prod_same θ ((0,0) : QuotientPoint) r,← ball_prod_same (0:ℝ) (0:ℝ) r]
    refine ⟨ball_subset_ball hαr.le hy,?_,?_⟩
    · rw [Real.ball_eq_Ioo,zero_sub,zero_add]
      exact ⟨(neg_lt_zero.mpr hr).trans_le hp₁,
        (le_add_of_nonneg_right hp₂).trans_lt hSum⟩
    · rw [Real.ball_eq_Ioo,zero_sub,zero_add]
      exact ⟨(neg_lt_zero.mpr hr).trans_le hp₂,
        (le_add_of_nonneg_left hp₁).trans_lt hSum⟩
  rw [sub_add_cancel]
  exact hLocal hPoint

end QG.Scalar.Measurements.Stations
