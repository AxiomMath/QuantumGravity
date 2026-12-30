import QG.Scalar.Measurements.Stations.Variation.StationVaryForm

/-! The two contributions to a change in the equatorial Wronskian. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationVary_split {b t : ℝ} (hb : 0 < b) (ht : t ≤ 0)
    {u v u' v' : ℝ × ℝ → ℝ} {W V : Label → ModeIndex → ℝ × ℝ → ℝ}
    (hW : StationWaveWard b t u v W) (hV : StationWaveWard b t u' v' V)
    {J K : ModeIndex → ℝ × ℝ → ℝ} (hJ : StationVarySlice b J) (hK : StationVarySlice b K)
    (w : Label) (S : Finset ModeIndex) :
    (∑ m ∈ S, (stationVaryPair b W J w m - stationVaryPair b V K w m)) =
      (∑ m ∈ S, stationVaryPair b W (J-K) w m) + ∑ m ∈ S, stationVaryPair b (W-V) K w m := by
  let B (A D : ℝ × ℝ → ℝ) (r : ℝ) :=
    A (0,r) * stationWaveTime D 1 (0,r) - stationWaveTime A 1 (0,r) * D (0,r)
  have wardRegular {P A : ℝ × ℝ → ℝ} {f : ℕ → ℝ → ℝ}
      (hA : StationWaveField b t 0 P A f) (r : ℝ) (hr : r ∈ Icc 0 b) :
      ContDiffAt ℝ 1 A (0,r) := by
    rcases hr.1.eq_or_lt with hr₀ | hr₀
    · subst r
      simpa only [stationWaveTime_zero] using (hA.axis 0 ⟨ht, hb.le⟩ 0 le_rfl).1
    · exact (hA.regular (0,r) ht (by simpa only [zero_add] using hr.2) hr₀).of_le (by norm_num)
  have sliceContinuous {A : ℝ × ℝ → ℝ}
      (hA : ∀ r ∈ Icc 0 b, ContinuousAt A (0,r)) : ContinuousOn (fun r => A (0,r)) (Icc 0 b) := by
    intro r hr
    exact ((hA r hr).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have pairIntegrable {A D : ℝ × ℝ → ℝ}
      (hA : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 A (0,r))
      (hD : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 D (0,r)) : IntervalIntegrable (B A D) volume 0 b := by
    have hValue {Y : ℝ × ℝ → ℝ} (hY : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 Y (0,r)) :=
      sliceContinuous (fun r hr => (hY r hr).continuousAt)
    have hTime {Y : ℝ × ℝ → ℝ} (hY : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 Y (0,r)) :=
      sliceContinuous (fun r hr => (stationWaveTime_regular 1 0 (hY r hr)).continuousAt)
    exact ContinuousOn.intervalIntegrable_of_Icc hb.le
      (((hValue hA).mul (hTime hD)).sub ((hTime hA).mul (hValue hD)))
  have timeSub {A D : ℝ × ℝ → ℝ} {r : ℝ} (hA : ContDiffAt ℝ 1 A (0,r))
      (hD : ContDiffAt ℝ 1 D (0,r)) :
      stationWaveTime (A-D) 1 (0,r) = stationWaveTime A 1 (0,r) - stationWaveTime D 1 (0,r) := by
    change iteratedDeriv 1 (fun s => A (s,r) - D (s,r)) 0 = _
    rw [iteratedDeriv_fun_sub (stationWaveTime_slice (j := 1) hA) (stationWaveTime_slice (j := 1) hD)]
    rfl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.type = .odd
  · have hWr := wardRegular (hW w m hm)
    have hVr := wardRegular (hV w m hm)
    have hJr (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (J m) (0,r) := by
      simpa only [stationWaveTime_zero] using (hJ m 0 (by decide)).1 r hr
    have hKr (r : ℝ) (hr : r ∈ Icc 0 b) : ContDiffAt ℝ 1 (K m) (0,r) := by
      simpa only [stationWaveTime_zero] using (hK m 0 (by decide)).1 r hr
    simp only [stationVaryPair, ite_eq_left hm, Pi.sub_apply]
    change ((∫ r in (0:ℝ)..b, B (W w m) (J m) r) - ∫ r in (0:ℝ)..b, B (V w m) (K m) r) =
      (∫ r in (0:ℝ)..b, B (W w m) (J m - K m) r) +
        ∫ r in (0:ℝ)..b, B (W w m - V w m) (K m) r
    rw [← intervalIntegral.integral_sub (pairIntegrable hWr hJr) (pairIntegrable hVr hKr),
      ← intervalIntegral.integral_add
        (pairIntegrable (D := J m - K m) hWr (fun r hr => (hJr r hr).sub (hKr r hr)))
        (pairIntegrable (A := W w m - V w m) (fun r hr => (hWr r hr).sub (hVr r hr)) hKr)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.le]
    intro r hr
    simp only [B, timeSub (hJr r hr) (hKr r hr), timeSub (hWr r hr) (hVr r hr), Pi.sub_apply]
    ring
  · simp only [stationVaryPair, ite_eq_right hm, sub_zero, add_zero]

end QG.Scalar.Measurements.Stations
