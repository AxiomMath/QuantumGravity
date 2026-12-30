import QG.Scalar.Laboratory.Controls.ScoreLow
import QG.Scalar.Laboratory.Controls.ScoreHigh

/-! Polynomial radius bounds for the single-mode score prices. -/

noncomputable section

open MeasureTheory
open scoped ENNReal Pointwise

namespace QG.Scalar.Laboratory
open ScalarModel

private def scoreUnitBallVolume : ℝ :=
  (volume (Metric.closedBall (0 : Space3) 1)).toReal

/-- Three-dimensional Lebesgue volume scales cubically on centered balls. -/
theorem scoreClosedBall_volume {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : Space3) R) =
      ENNReal.ofReal (R^3) * volume (Metric.closedBall (0 : Space3) 1) := by
  have he : R • Metric.closedBall (0 : Space3) 1 = Metric.closedBall 0 R := by
    rw [smul_closedBall R 0 zero_le_one, smul_zero, Real.norm_of_nonneg hR, mul_one]
  rw [← he, Measure.addHaar_smul_of_nonneg volume hR, finrank_euclideanSpace_fin]

private theorem scoreSqrt_le {R : ℝ} (hR : 1 ≤ R) : Real.sqrt R ≤ R := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hs : R ≤ R^2 := by
    nlinarith [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hR₀)

private theorem scoreSqrtWeight_le {R : ℝ} (hR : 1 ≤ R) :
    Real.sqrt (1 + R^2) ≤ Real.sqrt 2 * R := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have he : 1 + R^2 ≤ 2 * R^2 := by nlinarith
  calc
    _ ≤ Real.sqrt (2 * R^2) := Real.sqrt_le_sqrt he
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR₀]

private def scoreBallFactor : ℝ := 1 + Real.sqrt scoreUnitBallVolume

private theorem scoreBallFactor_pos : 0 < scoreBallFactor := by
  unfold scoreBallFactor
  positivity

/-- The factor for converting an L² price on the ball to an L¹+L² price
is bounded by a constant times radius squared for radii at least one. -/
theorem scoreBallFactor_bound {R : ℝ} (hR : 1 ≤ R) :
    1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal (scoreBallFactor * R^2) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hunit : volume (Metric.closedBall (0 : Space3) 1) = ENNReal.ofReal scoreUnitBallVolume := by
    exact (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  rw [scoreClosedBall_volume hR₀, hunit, ← ENNReal.ofReal_mul (pow_nonneg hR₀ _),
    ENNReal.ofReal_rpow_of_nonneg (by unfold scoreUnitBallVolume; positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hR3 : Real.sqrt (R^3) ≤ R^2 := by
    rw [pow_succ, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR₀, pow_two]
    exact mul_le_mul_of_nonneg_left (scoreSqrt_le hR) hR₀
  have hR2 : 1 ≤ R^2 := by nlinarith
  have hs : Real.sqrt (R^3 * scoreUnitBallVolume) ≤ Real.sqrt scoreUnitBallVolume * R^2 := by
    rw [Real.sqrt_mul (pow_nonneg hR₀ _), mul_comm (Real.sqrt scoreUnitBallVolume)]
    exact mul_le_mul_of_nonneg_right hR3 (Real.sqrt_nonneg _)
  unfold scoreBallFactor
  rw [add_mul, one_mul]
  exact add_le_add hR2 hs

private def scoreLowRadiusFactor (c : Constants) (s : ℕ) : ℝ :=
  (Real.sqrt 2)^s * (Real.sqrt (2 * c.hbar) / 2)

private def scoreHighRadiusFactor (c : Constants) (s : ℕ) : ℝ :=
  (Real.sqrt (1 + (139 : ℝ)^2) * Real.sqrt 2)^s *
    (Real.sqrt (2 * c.hbar) / 2) * Real.sqrt 140

private theorem scoreRadius_bound {R : ℝ} (hR : 1 ≤ R) (c : Constants)
    (s : ℕ) {D A : ℝ} (hDA : A ≤ D * R^(s+2)) :
    (1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ)) *
      ENNReal.ofReal (A / c.length) ≤
      ENNReal.ofReal ((scoreBallFactor * D / c.length) * R^(s+4)) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  calc
    _ ≤ ENNReal.ofReal (scoreBallFactor * R^2) *
        ENNReal.ofReal (D * R^(s+2) / c.length) :=
      mul_le_mul' (scoreBallFactor_bound hR)
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hDA hlen.le))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg scoreBallFactor_pos.le (pow_nonneg hR₀ _))]
      congr 1
      rw [pow_add R s 2, pow_add R s 4]
      ring

private theorem scoreLowRadius_bound (c : Constants) (s : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    scoreLowConstant c R s ≤
      ENNReal.ofReal ((scoreBallFactor * scoreLowRadiusFactor c s / c.length) * R^(s+4)) := by
  change (1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ)) *
    ENNReal.ofReal ((Real.sqrt (1+R^2))^s * (Real.sqrt (2*c.hbar) / 2) *
      Real.sqrt R * R / c.length) ≤ _
  apply scoreRadius_bound hR c s
  calc
    _ ≤ (Real.sqrt 2 * R)^s * (Real.sqrt (2*c.hbar) / 2) * R * R := by
      gcongr
      · exact scoreSqrtWeight_le hR
      · exact scoreSqrt_le hR
    _ = _ := by unfold scoreLowRadiusFactor; rw [mul_pow, pow_add R s 2]; ring

private theorem scoreHighRadius_bound (c : Constants) (s : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    scoreHighConstant c R s ≤
      ENNReal.ofReal ((scoreBallFactor * scoreHighRadiusFactor c s / c.length) * R^(s+4)) := by
  change (1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ)) *
    ENNReal.ofReal ((Real.sqrt (1+(139 : ℝ)^2) * Real.sqrt (1+R^2))^s *
      (Real.sqrt (2*c.hbar) / 2) * Real.sqrt 140 / c.length) ≤ _
  apply scoreRadius_bound hR c s
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  calc
    _ ≤ (Real.sqrt (1+(139 : ℝ)^2) * (Real.sqrt 2 * R))^s *
          (Real.sqrt (2*c.hbar) / 2) * Real.sqrt 140 := by
      gcongr
      exact scoreSqrtWeight_le hR
    _ = scoreHighRadiusFactor c s * R^s := by
      unfold scoreHighRadiusFactor
      rw [← mul_assoc _ (Real.sqrt 2), mul_pow]
      ring
    _ ≤ scoreHighRadiusFactor c s * R^(s+2) := by
      rw [pow_add R s 2, ← mul_assoc]
      exact le_mul_of_one_le_right (by unfold scoreHighRadiusFactor; positivity) (by nlinarith)

/-- One positive constant for both single-mode prices, uniform over all
aperture radii at least one at the specified Fourier order. -/
theorem scoreConstants_poly (c : Constants) (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      scoreLowConstant c R s ≤ ENNReal.ofReal (K * R^(s+4)) ∧
      scoreHighConstant c R s ≤ ENNReal.ofReal (K * R^(s+4)) := by
  let L := scoreBallFactor * scoreLowRadiusFactor c s / c.length
  let H := scoreBallFactor * scoreHighRadiusFactor c s / c.length
  have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hL : 0 ≤ L := div_nonneg (mul_nonneg scoreBallFactor_pos.le
    (by unfold scoreLowRadiusFactor; positivity)) hlen.le
  have hH : 0 ≤ H := div_nonneg (mul_nonneg scoreBallFactor_pos.le
    (by unfold scoreHighRadiusFactor; positivity)) hlen.le
  refine ⟨L + H + 1, by positivity, fun R hR => ⟨?_, ?_⟩⟩
  · exact (scoreLowRadius_bound c s hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show L ≤ L + H + 1 by linarith)
        (pow_nonneg (zero_le_one.trans hR) _)))
  · exact (scoreHighRadius_bound c s hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show H ≤ L + H + 1 by linarith)
        (pow_nonneg (zero_le_one.trans hR) _)))

end QG.Scalar.Laboratory
