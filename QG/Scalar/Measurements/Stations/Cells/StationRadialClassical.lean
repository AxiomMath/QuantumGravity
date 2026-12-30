import QG.Scalar.Measurements.Stations.Cells.StationRadialBootstrap
import QG.Scalar.Measurements.Stations.Cells.StationRadialOdd

/-! The positive-radius equation and the first derivatives at the regular axis. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero stationWaveTime_succ
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationRadialOdd_time (Y : ℝ × ℝ → ℝ) (j : ℕ) :
    stationWaveTime (stationRadialOdd Y) j = stationRadialOdd (stationWaveTime Y j) := by
  funext p
  by_cases hp : 0 ≤ p.2
  · simp only [stationWaveTime,stationRadialOdd,ite_eq_left hp]
  · simp only [stationWaveTime,stationRadialOdd,ite_eq_right hp,iteratedDeriv_fun_neg]

theorem stationRadialOdd_germ (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    stationRadialOdd Y =ᶠ[𝓝 p] Y := by
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  exact ite_eq_left (le_of_lt hq)

/-- Eliminate the incoming derivative from the characteristic system.
Only the order zero and order one identities are needed here. -/
theorem stationRadialClassical {O : Set (ℝ × ℝ)} (ho : IsOpen O)
    (hx : ∀ p ∈ O, 0 < p.2) {a : ℝ} {Y h f q : ℝ × ℝ → ℝ}
    {Z : ℕ → ℝ × ℝ → ℝ} {d : ℕ}
    (he : ∀ p, h p = f p - q p * Y p)
    (hY : ∀ j ≤ d+1, ∀ p ∈ O, HasDerivAt (fun r => stationWaveTime Y j (p.1,r))
      (stationWaveTime Y (j+1) p - 2*Z j p) p.2)
    (hZ : ∀ j ≤ d, ∀ p ∈ O, HasDerivAt (fun r => Z j (p.1,r))
      ((stationWaveTime h j p - a/p.2^2 * stationWaveTime Y j p)/2 - Z (j+1) p) p.2)
    (p : ℝ × ℝ) (hp : p ∈ O) :
    stationWaveResidual (fun z => a/z.2^2 + q z) (stationRadialOdd Y) p = f p := by
  have hGerm : (fun r => radialSliceDeriv (stationRadialOdd Y) (p.1,r)) =ᶠ[𝓝 p.2]
      (fun r => stationWaveTime Y 1 (p.1,r) - 2*Z 0 (p.1,r)) := by
    have hLine : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hLine.eventually (ho.eventually_mem hp)] with r hr
    have hD := hY 0 (Nat.zero_le _) (p.1,r) hr
    rw [stationWaveTime_zero] at hD
    have hSlice : Tendsto (fun x : ℝ => (p.1,x)) (𝓝 r) (𝓝 (p.1,r)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact (hD.congr_of_eventuallyEq
      ((stationRadialOdd_germ Y _ (hx _ hr)).comp_tendsto hSlice)).deriv
  have hD := ((hY 1 (by omega) p hp).sub
    ((hZ 0 (Nat.zero_le _) p hp).const_mul 2)).congr_of_eventuallyEq hGerm
  have hxx : radialSliceDeriv (radialSliceDeriv (stationRadialOdd Y)) p =
      stationWaveTime Y 2 p - 2*Z 1 p -
        2*((h p - a/p.2^2 * Y p)/2 - Z 1 p) := by
    simp only [stationWaveTime_zero] at hD
    exact hD.deriv
  have htt : angularSliceDeriv (angularSliceDeriv (stationRadialOdd Y)) p =
      stationWaveTime Y 2 p := by
    have h₂ (g : ℝ × ℝ → ℝ) : stationWaveTime g 2 =
        angularSliceDeriv (angularSliceDeriv g) := by
      rw [stationWaveTime_succ,stationWaveTime_succ,stationWaveTime_zero]
    rw [← h₂,stationRadialOdd_time]
    exact ite_eq_left (hx p hp).le
  rw [stationWaveResidual,hxx,htt,(stationRadialOdd_germ Y p (hx p hp)).eq_of_nhds,he]
  ring

end QG.Scalar.Measurements.Stations
