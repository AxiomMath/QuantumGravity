import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import Mathlib.MeasureTheory.Function.L2Space

/-! Control the two consecutive time-slice norms by the physical energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem stationWaveLp_norm_sq {f : ℝ → ℝ} (u : Lp ℝ 2 (volume : Measure ℝ))
    (hu : ⇑u =ᵐ[volume] fun x => if 0 < x then f x else 0) :
    ‖u‖^2 = ∫ x in Ioi (0:ℝ), (u x)^2 := by
  calc
    ‖u‖^2 = ∫ x, (u x)^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    _ = ∫ x, (Ioi (0:ℝ)).indicator (fun x => (u x)^2) x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      by_cases h : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
      · have hzero : u x = 0 := by simpa only [ite_eq_right h] using hx
        rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h),hzero,zero_pow (by decide)]
    _ = _ := integral_indicator measurableSet_Ioi

/-- The weight needs to be at least one only where the lower time jet is nonzero. -/
theorem stationWaveVelocity {Y W : ℝ × ℝ → ℝ} {s : ℝ} {j : ℕ}
    {U V : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : ⇑U =ᵐ[volume] fun x => if 0 < x then stationWaveTime Y j (s,x) else 0)
    (hv : ⇑V =ᵐ[volume] fun x => if 0 < x then stationWaveTime Y (j+1) (s,x) else 0)
    (hw : ∀ x : ℝ, 0 < x → stationWaveTime Y j (s,x) = 0 ∨ 1 ≤ W (s,x))
    (hi : IntegrableOn (fun x => stationWaveDensity W (stationWaveTime Y j) (s,x)) (Ioi 0)) :
    ‖U‖^2 + ‖V‖^2 ≤ ∫ x in Ioi (0:ℝ), stationWaveDensity W (stationWaveTime Y j) (s,x) := by
  have hSq (u : Lp ℝ 2 (volume : Measure ℝ)) : Integrable (fun x => (u x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (Lp.memLp u).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  rw [stationWaveLp_norm_sq U hu,stationWaveLp_norm_sq V hv,
    ← integral_add (hSq U).integrableOn (hSq V).integrableOn]
  apply integral_mono_ae ((hSq U).add (hSq V)).integrableOn hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hu,ae_restrict_of_ae hv]
    with x hx hU hV
  have hx' : 0 < x := hx
  have hMass : (stationWaveTime Y j (s,x))^2 ≤ W (s,x) * (stationWaveTime Y j (s,x))^2 := by
    rcases hw x hx' with hz | hW
    · simp [hz]
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (sq_nonneg (stationWaveTime Y j (s,x)))
  change (U x)^2 + (V x)^2 ≤ _
  simp only [hU,hV,ite_eq_left hx']
  rw [stationWaveDensity, ← stationWaveTime_succ]
  linarith only [hMass, sq_nonneg (radialSliceDeriv (stationWaveTime Y j) (s,x))]

end QG.Scalar.Measurements.Stations
