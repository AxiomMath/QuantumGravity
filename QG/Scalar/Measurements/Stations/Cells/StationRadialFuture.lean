import QG.Scalar.Measurements.Stations.Cells.StationRadialSolve

/-! Vanishing of the time jets up to and including the upper face. -/

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationRadialData.future {R b : ℝ} {d : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : StationRadialData d f)
    (hs : ∀ p : ℝ × ℝ, b ≤ p.1 + stationRadialRadius R p.2 → f p = 0)
    (j : ℕ) (hj : j ≤ d) (p : ℝ × ℝ) (hp : b ≤ p.1 + stationRadialRadius R p.2) :
    stationWaveTime f j p = 0 := by
  have hOpen (s : ℝ) (h : b < s + stationRadialRadius R p.2) :
      stationWaveTime f j (s,p.2) = 0 := by
    have he : (fun t => f (t,p.2)) =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
      filter_upwards [eventually_gt_nhds (show b - stationRadialRadius R p.2 < s by
        linarith only [h])] with t ht
      exact hs (t,p.2) (sub_le_iff_le_add.mp ht.le)
    exact (he.iteratedDeriv_eq j).trans iteratedDeriv_fun_const_zero
  have hc : Continuous (fun s => stationWaveTime f j (s,p.2)) :=
    (hf.continuous j hj).comp (continuous_id.prodMk continuous_const)
  have he : EqOn (fun s => stationWaveTime f j (s,p.2)) (fun _ => 0) (Ioi p.1) :=
    fun s h => hOpen s (hp.trans_lt (add_lt_add_left h _))
  exact he.closure hc continuous_const (by rw [closure_Ioi]; exact self_mem_Ici)

theorem stationRadialIntegral_deriv {R T : ℝ} {d : ℕ} {P : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ht : ∀ x : ℝ, ContDiff ℝ (↑d : WithTop ℕ∞)
      (fun s => stationRadialIntegral P R T 0 g (s,x)))
    (j : ℕ) (hj : j < d) (t x : ℝ) :
    HasDerivAt (fun s => stationWaveTime (stationRadialIntegral P R T 0 g) j (s,x))
      (stationWaveTime (stationRadialIntegral P R T 0 g) (j+1) (t,x)) t := by
  simp only [stationWaveTime,iteratedDeriv_succ]
  exact ((ht x).differentiable_iteratedDeriv j (by exact_mod_cast hj) t).hasDerivAt

end QG.Scalar.Measurements.Stations
