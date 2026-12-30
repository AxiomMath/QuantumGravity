import QG.Scalar.Measurements.Stations.Waves.StationWaveBallIntegral
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallPrice
import QG.Boson.RealFrame.Space

/-! An integrated moving-ball estimate for the physical amplitude norm. -/

open QG.ScalarModel QG.Boson MeasureTheory Metric
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardBallNorm :
    ∃ C > (0:ℝ), ∀ {M : ℝ}, 0 ≤ M → ∀ v : RealFrameAmbient,
      (∀ y : Space3, (∫ k in closedBall y 1, ‖v k‖^2) ≤ (M/(1+‖y‖)^2)^2) →
      ‖v‖ ≤ C*M := by
  let B := volume.real (closedBall (0 : Space3) 1)
  have hB : 0 < B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  let decay (y : Space3) : ℝ := ((1 + ‖y‖) ^ 2)⁻¹
  have hDecayInt : Integrable (fun y => decay y ^ 2) := by
    refine (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 4)
      (by norm_num [Space3, finrank_euclideanSpace_fin])).congr ?_
    exact ae_of_all _ fun y => by
      change (1 + ‖y‖) ^ (-(4 : ℝ)) = (((1 + ‖y‖) ^ 2)⁻¹) ^ 2
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y‖), Real.rpow_ofNat, inv_pow, ← pow_mul]
  let K := ∫ y, decay y ^ 2
  have hK : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hRatio : 0 ≤ K / B := div_nonneg hK hB.le
  refine ⟨Real.sqrt (K / B) + 1, by positivity, ?_⟩
  intro M hM v bound
  have hMass := stationWaveBallIntegral (fun k : Space3 => ‖v k‖ ^ 2)
    ((Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  dsimp only at hMass
  have hNorm : (∫ k : Space3, ‖v k‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) v, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
    exact integral_congr_ae (ae_of_all _ fun k => norm_sq_eq_re_inner (𝕜 := ℂ) (v k))
  have hSquared : B * ‖v‖ ^ 2 ≤ M ^ 2 * K := by
    calc
      _ = ∫ y : Space3, ∫ k in closedBall y 1, ‖v k‖ ^ 2 := by rw [hMass.2, hNorm]
      _ ≤ ∫ y, M ^ 2 * decay y ^ 2 := by
        refine integral_mono hMass.1 (hDecayInt.const_mul (M ^ 2)) fun y => ?_
        simpa only [decay, div_eq_mul_inv, mul_pow] using bound y
      _ = _ := integral_const_mul _ _
  have hBound : ‖v‖ ≤ Real.sqrt (K / B) * M := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hM)
    rw [mul_pow, Real.sq_sqrt hRatio, div_mul_eq_mul_div]
    exact (le_div_iff₀ hB).mpr (by simpa only [mul_comm (‖v‖ ^ 2) B, mul_comm K (M ^ 2)] using hSquared)
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM)

end QG.Scalar.Measurements.Stations
