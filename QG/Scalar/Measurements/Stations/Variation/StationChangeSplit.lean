import QG.Scalar.Measurements.Stations.Variation.StationVarySplit

/-! The configuration and velocity contributions of the moving odd fields. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationChange_split {b : ℝ} (hb : 0 < b) {u v u' v' : QuotientPoint → ℝ}
    {W V : Label → ModeIndex → QuotientPoint → ℝ}
    (hW : StationWaveWard b 0 u v W) (hV : StationWaveWard b 0 u' v' V)
    {J : ModeIndex → QuotientPoint → ℝ} (hJ : StationVarySlice b J)
    (w : Label) (S : Finset ModeIndex) :
    let S₀ := S.filter fun m => m.type = .odd
    let f := fun m r => stationWaveTime (W w m) 1 (0,r)
    let g := fun m r => stationWaveTime (V w m) 1 (0,r)
    (∀ m ∈ S₀, ContinuousOn (f m) (Icc 0 b) ∧ ContinuousOn (g m) (Icc 0 b)) ∧
    (∑ m ∈ S, stationVaryPair b (W-V) J w m) =
      (∑ m ∈ S₀, ∫ r in (0:ℝ)..b, (W w m (0,r) - V w m (0,r)) *
        stationWaveTime (J m) 1 (0,r)) -
      ∑ m ∈ S₀, ∫ r in (0:ℝ)..b, (f m r - g m r) * J m (0,r) := by
  intro S₀ f g
  have wardRegular {P A : QuotientPoint → ℝ} {F : ℕ → ℝ → ℝ}
      (hA : StationWaveField b 0 0 P A F) (r : ℝ) (hr : r ∈ Icc 0 b) :
      ContDiffAt ℝ 1 A (0,r) := by
    rcases hr.1.eq_or_lt with rfl | hr₀
    · simpa only [stationWaveTime_zero] using (hA.axis 0 ⟨le_rfl,hb.le⟩ 0 le_rfl).1
    · exact (hA.regular (0,r) le_rfl (by simpa only [zero_add] using hr.2) hr₀).of_le (by norm_num)
  have sliceContinuous {A : QuotientPoint → ℝ}
      (hA : ∀ r ∈ Icc 0 b, ContinuousAt A (0,r)) :
      ContinuousOn (fun r => A (0,r)) (Icc 0 b) := by
    intro r hr
    exact ((hA r hr).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have wardTime {P A : QuotientPoint → ℝ} {F : ℕ → ℝ → ℝ}
      (hA : StationWaveField b 0 0 P A F) :
      ContinuousOn (fun r => stationWaveTime A 1 (0,r)) (Icc 0 b) :=
    sliceContinuous (fun r hr => (stationWaveTime_regular 1 0 (wardRegular hA r hr)).continuousAt)
  refine ⟨?_, ?_⟩
  · intro m hm
    have hOdd := (Finset.mem_filter.mp hm).2
    exact ⟨wardTime (hW w m hOdd), wardTime (hV w m hOdd)⟩
  · rw [← Finset.sum_sub_distrib, show S₀ = S.filter (fun m => m.type = .odd) from rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.type = .odd
    · simp only [stationVaryPair, ite_eq_left hm, Pi.sub_apply]
      have hWr := wardRegular (hW w m hm)
      have hVr := wardRegular (hV w m hm)
      have hWvalue : ContinuousOn (fun r => W w m (0,r)) (Icc 0 b) :=
        sliceContinuous (fun r hr => (hWr r hr).continuousAt)
      have hVvalue : ContinuousOn (fun r => V w m (0,r)) (Icc 0 b) :=
        sliceContinuous (fun r hr => (hVr r hr).continuousAt)
      have hJvalue : ContinuousOn (fun r => J m (0,r)) (Icc 0 b) := by
        apply sliceContinuous
        intro r hr
        simpa only [stationWaveTime_zero] using ((hJ m 0 (by decide)).1 r hr).continuousAt
      have hJtime : ContinuousOn (fun r => stationWaveTime (J m) 1 (0,r)) (Icc 0 b) :=
        sliceContinuous (fun r hr => ((hJ m 1 le_rfl).1 r hr).continuousAt)
      have hConfiguration : IntervalIntegrable (fun r =>
          (W w m (0,r) - V w m (0,r)) * stationWaveTime (J m) 1 (0,r)) volume 0 b :=
        ((hWvalue.sub hVvalue).mul hJtime).intervalIntegrable_of_Icc hb.le
      have hVelocity : IntervalIntegrable (fun r => (f m r - g m r) * J m (0,r)) volume 0 b :=
        (((wardTime (hW w m hm)).sub (wardTime (hV w m hm))).mul hJvalue).intervalIntegrable_of_Icc hb.le
      change (∫ r in (0:ℝ)..b, (W w m (0,r) - V w m (0,r)) * stationWaveTime (J m) 1 (0,r) -
        stationWaveTime (W w m - V w m) 1 (0,r) * J m (0,r)) = _
      rw [← intervalIntegral.integral_sub hConfiguration hVelocity]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.le]
      intro r hr
      have hTime : stationWaveTime (W w m - V w m) 1 (0,r) = f m r - g m r := by
        change iteratedDeriv 1 (fun s => W w m (s,r) - V w m (s,r)) 0 = _
        rw [iteratedDeriv_fun_sub (stationWaveTime_slice (j := 1) (hWr r hr))
          (stationWaveTime_slice (j := 1) (hVr r hr))]
        rfl
      simp only [hTime]
    · simp only [stationVaryPair, ite_eq_right hm]

end QG.Scalar.Measurements.Stations
