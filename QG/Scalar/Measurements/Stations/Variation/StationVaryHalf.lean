import QG.Scalar.Measurements.Stations.Variation.StationVaryCutoff
import QG.Scalar.Measurements.Stations.Variation.StationVaryIntegral

/-! Recover half a derivative in energy coordinates from the two integer bounds. -/

open Filter MeasureTheory Set QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationVary_half {C : ℝ} (hC : 0 ≤ C) (T : Amp → Amp)
    (hT : ∀ v, SmoothEnergy v → X 2 (T v) ∧ normAmp (T v) ≤ C * normAmp v ∧
      xNorm 2 (T v) ≤ C * xNorm 2 v)
    (hSub : ∀ v u, SmoothEnergy v → SmoothEnergy u → T (v-u) =ᵐ[volume] T v - T u)
    {v : Amp} (hv : SmoothEnergy v) :
    normAmp (weightedAmp (T v) (fun p => Real.sqrt (ScalarModel.bracket p))) ≤
      2*C * normAmp (weightedAmp v (fun p => Real.sqrt (ScalarModel.bracket p))) := by
  let f (u : Amp) (t : ℝ) :=
    normAmp (weightedAmp u (fun p => min 1 (ScalarModel.bracket p ^ 2 / t^2))) ^ 2
  obtain ⟨hi,he⟩ := stationVary_integral (hv 2)
  obtain ⟨hi',he'⟩ := stationVary_integral (hT v hv).1
  have hb : (∫ t in Ioi (0:ℝ), f (T v) t) ≤ ∫ t in Ioi (0:ℝ), (2*C)^2 * f v t := by
    refine integral_mono_ae hi' (hi.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [f]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (stationVary_cutoff hC T hT hSub hv ht) 2
  rw [integral_const_mul, he', he, mul_left_comm ((2*C)^2)] at hb
  have hsq := le_of_mul_le_mul_left hb (by norm_num : (0:ℝ) < 4/3)
  rw [← mul_pow] at hsq
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hC)
    (Real.sqrt_nonneg _))).mp hsq

end QG.Scalar.Measurements.Stations
