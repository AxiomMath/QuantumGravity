import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Cartesian volume bounds for the translated Newton position window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

set_option autoImplicit false

private theorem position_ball_sqrt (x : Space3) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (volume.real (Metric.ball x r)) = Real.sqrt (4 * Real.pi / 3) * (r * Real.sqrt r) := by
  have hVolume : volume.real (Metric.ball x r) = (4 * Real.pi / 3) * (r ^ 2 * r) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
    ring
  rw [hVolume, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi / 3),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- One constant controls the pointwise size and the scaled L² norm of
every translated compact position bump. -/
theorem newton_position_bump_volume : ∃ B > (0 : ℝ), ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ x : Space3,
    let f := fun b : Space3 => trialPositionBump (ℓ⁻¹ • (b - x))
    Measurable f ∧ (∀ b, |f b| ≤ B) ∧ ∃ hf : MemLp f 2 volume,
      ‖hf.toLp f‖ ≤ B * (ℓ * Real.sqrt ℓ) := by
  let K := Real.sqrt (4 * Real.pi / 3) * (2 * Real.sqrt 2)
  let B := max 1 K
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ℓ hℓ x
  let f := fun b : Space3 => trialPositionBump (ℓ⁻¹ • (b - x))
  let S := Metric.ball x (2 * ℓ)
  let I : Space3 → ℝ := S.indicator fun _ => 1
  have hℓ' : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hmeas : Measurable f := (trialPositionBump_contDiff 0).continuous.measurable.comp
    ((measurable_id.sub measurable_const).const_smul ℓ⁻¹)
  have hSize (b : Space3) : |f b| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
  have hMajor (b : Space3) : ‖f b‖ ≤ I b := by
    by_cases hb : b ∈ S
    · simpa only [I, indicator_of_mem hb, Real.norm_eq_abs] using hSize b
    · have hOut : 2 * ℓ ≤ ‖b - x‖ := le_of_not_gt fun ht =>
        hb (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      have hOff : 2 ≤ ‖ℓ⁻¹ • (b - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ'.le)]
        calc
          2 = ℓ⁻¹ * (2 * ℓ) := by field_simp [hℓ'.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hOut (inv_nonneg.mpr hℓ'.le)
      simp only [f, trialPositionBump_zero hOff, norm_zero, I, indicator_of_notMem hb, le_refl]
  have hI : MemLp I 2 volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (.inr measure_ball_lt_top.ne)
  have hf : MemLp f 2 volume := hI.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hMajor)
  refine ⟨hmeas, fun b => (hSize b).trans (le_max_left _ _), hf, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, toReal_eLpNorm]
  refine (lpNorm_mono_real hI hMajor).trans ?_
  have hBall : lpNorm I 2 volume = Real.sqrt (volume.real S) := by
    rw [← toReal_eLpNorm, eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet
      (by norm_num) (by norm_num), ENNReal.toReal_mul, toReal_enorm, norm_one, one_mul,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Measure.real]
  rw [hBall, position_ball_sqrt x (by positivity : 0 ≤ 2 * ℓ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = K * (ℓ * Real.sqrt ℓ) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity)

end QG.Scalar.Laboratory
