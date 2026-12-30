import QG.Scalar.Measurements.Stations.Pulses.StationPulseBend
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private pulseSharpAdd pulseSharpSub pulseSharpSmul pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α β : Type} [Fintype α] [Fintype β]

/-- The second logarithmic coefficient is skew and has the required action on the base frame. -/
theorem stationPulseSecond (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (ha : symplecticAdjoint A * A = 1)
    (hd : symplecticAdjoint A * D + symplecticAdjoint D * A = 0)
    (he : symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0) :
    let K₀ := stationPulseJet A D
    let K₁ := stationPulseJet A E + stationPulseBend A D
    symplecticAdjoint K₁ = -K₁ ∧ K₁ * A + (1/2:ℝ) • (K₀ * D) = E := by
  intro K₀ K₁
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint D
  let Z := symplecticAdjoint E
  have hXA : X * A = 1 := ha
  have hD : Y * A = -(X * D) := eq_neg_of_add_eq_zero_right hd
  have hE : Z * A = -(X * E + Y * D) := by
    apply eq_neg_of_add_eq_zero_right
    rw [add_right_comm]
    exact he
  have hX : symplecticAdjoint X = A := pulseSharpSharp A
  have hY : symplecticAdjoint Y = D := pulseSharpSharp D
  have hZ : symplecticAdjoint Z = E := pulseSharpSharp E
  let bend := D * (X * D) * X + A * (Y * D) * X + A * (X * D) * Y
  have hK₁ : K₁ = E * X - A * Z - A * (X * E) * X + (-(1/2):ℝ) • bend := rfl
  constructor
  · rw [hK₁]
    dsimp only [bend]
    simp only [pulseSharpAdd, pulseSharpSub, pulseSharpSmul, pulseSharpMul, hX, hY, hZ]
    change A * Z - E * X - A * ((Z * A) * X) +
        (-(1/2):ℝ) • (A * ((Y * A) * Y) + A * ((Y * D) * X) + D * ((Y * A) * X)) = _
    rw [hD, hE]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, smul_add, smul_neg]
    module
  · rw [hK₁]
    change (E * X - A * Z - A * (X * E) * X + (-(1/2):ℝ) • bend) * A +
      (1/2:ℝ) • ((D * X - A * Y - A * (X * D) * X) * D) = E
    simp only [bend, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hXA,
      Matrix.mul_one, hD, hE, Matrix.mul_neg, Matrix.mul_add,
      smul_add, smul_sub, smul_neg]
    module

theorem stationPulseBend_bound (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖stationPulseBend A D‖ ≤ 2*‖A‖^2*‖D‖^2 := by
  have hZero : stationPulseBend A 0 = 0 := by
    simpa only [zero_smul, zero_pow two_ne_zero] using stationPulseBend_smul A D 0
  simpa only [hZero, sub_zero, norm_zero, add_zero, pow_two, mul_assoc] using
    stationPulseBend_change A D 0

end QG.Scalar.Measurements.Stations
