import QG.Scalar.Laboratory.Communication.Probes.ListOn
import QG.Scalar.Laboratory.Communication.Probes.ListOff

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- One constant controls the two operator prices and the logarithmic
exponent. It is chosen before the width and centre. -/
theorem list_width (m : ℕ) {C D A : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ B ≥ (0 : ℝ), ∀ ρ ≥ (2 : ℝ),
      (C + 1) * (6 * (1 + Real.log ρ))^m * (D * ρ^(-3 : ℤ)) + A * ρ^(-3 : ℤ) ≤
        B * ρ^(-3 : ℤ) * (1 + Real.log ρ)^B := by
  let P := (C+1) * 6^m * D
  let B := P + A + m
  have hP : 0 ≤ P := by unfold P; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro ρ hρ
  have hL : 1 ≤ 1 + Real.log ρ := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hW : 0 ≤ ρ^(-3 : ℤ) := zpow_nonneg (by linarith) _
  have hPow : (1 + Real.log ρ)^m ≤ (1 + Real.log ρ)^B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_left (add_nonneg hP hA))
  calc
    _ = P * ρ^(-3 : ℤ) * (1 + Real.log ρ)^m + A * ρ^(-3 : ℤ) := by
      rw [mul_pow]
      unfold P
      ring
    _ ≤ P * ρ^(-3 : ℤ) * (1 + Real.log ρ)^B + A * ρ^(-3 : ℤ) * (1 + Real.log ρ)^B :=
      add_le_add (mul_le_mul_of_nonneg_left hPow (mul_nonneg hP hW))
        (le_mul_of_one_le_right (mul_nonneg hA hW) (Real.one_le_rpow hL hB))
    _ = (P + A) * ρ^(-3 : ℤ) * (1 + Real.log ρ)^B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg m)) hW)
      (Real.rpow_nonneg (zero_le_one.trans hL) _)

end QG.Scalar.Measurements.Laboratory
