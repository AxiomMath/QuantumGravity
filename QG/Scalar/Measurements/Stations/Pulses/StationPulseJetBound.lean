import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

/-! The first jet of the moving exchange and its operator-norm estimate. -/

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private pulseSharpAdd pulseSharpSub pulseSharpSmul pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private pulseMidNormMulThree from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β]

theorem stationPulseJet_tangent (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (ha : symplecticAdjoint A * A = 1)
    (hd : symplecticAdjoint A * D + symplecticAdjoint D * A = 0) :
    symplecticAdjoint (stationPulseJet A D) = -stationPulseJet A D ∧
      stationPulseJet A D * A = D := by
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint D
  let T := X * D
  have hCross : Y * A = -T := eq_neg_of_add_eq_zero_right hd
  have hT : symplecticAdjoint T = -T := by
    change symplecticAdjoint (symplecticAdjoint A * D) = _
    rw [pulseSharpMul, pulseSharpSharp]
    exact hCross
  have hCorrection : symplecticAdjoint (A * T * X) = -(A * T * X) := by
    rw [pulseSharpMul, pulseSharpMul, show symplecticAdjoint X = A from pulseSharpSharp A, hT]
    simp only [X, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  constructor
  · change symplecticAdjoint (D * X - A * Y - A * T * X) = -(D * X - A * Y - A * T * X)
    rw [pulseSharpSub, pulseSharpSub, pulseSharpMul D X, pulseSharpMul A Y,
      show symplecticAdjoint X = A from pulseSharpSharp A,
      show symplecticAdjoint Y = D from pulseSharpSharp D, hCorrection]
    abel
  · change (D * X - A * Y - A * T * X) * A = D
    have hId : X * A = 1 := ha
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc D X A, hId, Matrix.mul_one,
      Matrix.mul_assoc A Y A, hCross, Matrix.mul_neg,
      Matrix.mul_assoc (A * T) X A, hId, Matrix.mul_one]
    abel

theorem stationPulseJet_bound (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖stationPulseJet A D‖ ≤ (2*‖A‖ + ‖A‖^3)*‖D‖ := by
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint D
  change ‖D * X - A * Y - A * (X * D) * X‖ ≤ _
  have hFirst : ‖D * X‖ ≤ ‖D‖ * ‖A‖ := by
    simpa only [X, stationPulseSharpNorm] using Matrix.l2_opNorm_mul D X
  have hSecond : ‖A * Y‖ ≤ ‖A‖ * ‖D‖ := by
    simpa only [Y, stationPulseSharpNorm] using Matrix.l2_opNorm_mul A Y
  have hThird : ‖A * (X * D) * X‖ ≤ ‖A‖ * (‖A‖ * ‖D‖) * ‖A‖ := by
    refine (pulseMidNormMulThree A (X * D) X).trans ?_
    have hX : ‖X‖ = ‖A‖ := stationPulseSharpNorm A
    have hProduct : ‖X * D‖ ≤ ‖A‖ * ‖D‖ := by
      simpa only [hX] using Matrix.l2_opNorm_mul X D
    exact mul_le_mul (mul_le_mul_of_nonneg_left hProduct (norm_nonneg A)) hX.le
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ (‖D * X‖ + ‖A * Y‖) + ‖A * (X * D) * X‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖D‖ * ‖A‖ + ‖A‖ * ‖D‖) + ‖A‖ * (‖A‖ * ‖D‖) * ‖A‖ :=
      add_le_add (add_le_add hFirst hSecond) hThird
    _ = _ := by ring

theorem stationPulseJet_fit (A Δ D E : Matrix (AxisIndex α) (AxisIndex β) ℝ) (s : ℝ) :
    ‖stationPulseJet A Δ - (s • stationPulseJet A D + s^2 • stationPulseJet A E)‖ ≤
      (2*‖A‖ + ‖A‖^3)*‖Δ - (s • D + s^2 • E)‖ := by
  have hFit : stationPulseJet A (Δ - (s • D + s^2 • E)) =
      stationPulseJet A Δ - (s • stationPulseJet A D + s^2 • stationPulseJet A E) := by
    simp only [stationPulseJet, pulseSharpSub, pulseSharpAdd, pulseSharpSmul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [← hFit]
  exact stationPulseJet_bound A _

end QG.Scalar.Measurements.Stations
