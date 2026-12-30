import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private pulseSharpAdd pulseSharpSub pulseSharpSmul
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private pulseMidNormMulThree from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α β : Type} [Fintype α] [Fintype β]

private theorem pulseBendNormMulFour (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (B : Matrix (AxisIndex β) (AxisIndex α) ℝ) (C : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (D : Matrix (AxisIndex β) (AxisIndex α) ℝ) :
    ‖A * (B * C) * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ := by
  refine (pulseMidNormMulThree A (B*C) D).trans ?_
  rw [mul_assoc ‖A‖ ‖B‖ ‖C‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul B C) (norm_nonneg A)) (norm_nonneg D)

def stationPulseBend (A Δ : Matrix (AxisIndex α) (AxisIndex β) ℝ) :=
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint Δ
  (-(1/2):ℝ) • (Δ * (X * Δ) * X + A * (Y * Δ) * X + A * (X * Δ) * Y)

theorem stationPulseBend_error (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    {M : ℝ} (hM : 1 ≤ M) (ha : ‖A‖ ≤ M) (hd : ‖B-A‖ ≤ 1) :
    let Δ := B-A
    ‖stationPulseJet ((1/2:ℝ) • (A+B)) Δ -
      (stationPulseJet A Δ + stationPulseBend A Δ)‖ ≤ M*‖Δ‖^3 := by
  intro Δ
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint Δ
  let cubic := Δ * (Y * Δ) * X + Δ * (X * Δ) * Y + A * (Y * Δ) * Y
  let quartic := Δ * (Y * Δ) * Y
  have hMid : (1/2:ℝ) • (A+B) = A + (1/2:ℝ) • Δ := by
    dsimp only [Δ]
    module
  have hExpand : stationPulseJet ((1/2:ℝ) • (A+B)) Δ -
      (stationPulseJet A Δ + stationPulseBend A Δ) =
        (-(1/4):ℝ) • cubic - (1/8:ℝ) • quartic := by
    rw [hMid]
    simp only [stationPulseJet, stationPulseBend, cubic, quartic, X, Y, pulseSharpAdd,
      pulseSharpSmul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul]
    module
  have hX : ‖X‖ = ‖A‖ := stationPulseSharpNorm A
  have hY : ‖Y‖ = ‖Δ‖ := stationPulseSharpNorm Δ
  have hCubic₁ : ‖Δ * (Y * Δ) * X‖ ≤ ‖A‖ * ‖Δ‖^3 :=
    (pulseBendNormMulFour Δ Y Δ X).trans_eq (by rw [hX, hY]; ring)
  have hCubic₂ : ‖Δ * (X * Δ) * Y‖ ≤ ‖A‖ * ‖Δ‖^3 :=
    (pulseBendNormMulFour Δ X Δ Y).trans_eq (by rw [hX, hY]; ring)
  have hCubic₃ : ‖A * (Y * Δ) * Y‖ ≤ ‖A‖ * ‖Δ‖^3 :=
    (pulseBendNormMulFour A Y Δ Y).trans_eq (by rw [hY]; ring)
  have hCubic : ‖cubic‖ ≤ 3*‖A‖*‖Δ‖^3 := calc
    _ ≤ (‖Δ * (Y * Δ) * X‖ + ‖Δ * (X * Δ) * Y‖) + ‖A * (Y * Δ) * Y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖A‖ * ‖Δ‖^3 + ‖A‖ * ‖Δ‖^3) + ‖A‖ * ‖Δ‖^3 :=
      add_le_add (add_le_add hCubic₁ hCubic₂) hCubic₃
    _ = _ := by ring
  have hQuartic : ‖quartic‖ ≤ ‖Δ‖^4 :=
    (pulseBendNormMulFour Δ Y Δ Y).trans_eq (by rw [hY]; ring)
  have hΔ₃ : 0 ≤ ‖Δ‖^3 := by positivity
  have hΔ₄ : ‖Δ‖^4 ≤ ‖Δ‖^3 := by
    rw [pow_succ ‖Δ‖ 3]
    exact mul_le_of_le_one_right hΔ₃ hd
  rw [hExpand]
  calc
    _ ≤ ‖(-(1/4):ℝ) • cubic‖ + ‖(1/8:ℝ) • quartic‖ := norm_sub_le _ _
    _ = (1/4:ℝ) * ‖cubic‖ + (1/8:ℝ) * ‖quartic‖ := by
      norm_num [norm_smul, Real.norm_eq_abs]
    _ ≤ (1/4:ℝ) * (3*‖A‖*‖Δ‖^3) + (1/8:ℝ) * ‖Δ‖^4 :=
      add_le_add (mul_le_mul_of_nonneg_left hCubic (by norm_num))
        (mul_le_mul_of_nonneg_left hQuartic (by norm_num))
    _ = (3/4:ℝ) * (‖A‖ * ‖Δ‖^3) + (1/8:ℝ) * ‖Δ‖^4 := by ring
    _ ≤ (3/4:ℝ) * (M * ‖Δ‖^3) + (1/8:ℝ) * (M * ‖Δ‖^3) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hΔ₃) (by norm_num))
        (mul_le_mul_of_nonneg_left (hΔ₄.trans (le_mul_of_one_le_left hΔ₃ hM)) (by norm_num))
    _ = (7/8:ℝ) * (M * ‖Δ‖^3) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hM) hΔ₃) (by norm_num)

private def pulseBendPair (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ) :=
  let X := symplecticAdjoint A
  D * (X * E) * X + A * (symplecticAdjoint D * E) * X + A * (X * D) * symplecticAdjoint E

private theorem pulseBendPairNorm (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖pulseBendPair A D E‖ ≤ 3*‖A‖^2*‖D‖*‖E‖ := by
  let X := symplecticAdjoint A
  have hX : ‖X‖ = ‖A‖ := stationPulseSharpNorm A
  have h₁ : ‖D * (X * E) * X‖ ≤ ‖A‖^2*‖D‖*‖E‖ :=
    (pulseBendNormMulFour D X E X).trans_eq (by rw [hX]; ring)
  have h₂ : ‖A * (symplecticAdjoint D * E) * X‖ ≤ ‖A‖^2*‖D‖*‖E‖ :=
    (pulseBendNormMulFour A (symplecticAdjoint D) E X).trans_eq
      (by rw [hX, stationPulseSharpNorm D]; ring)
  have h₃ : ‖A * (X * D) * symplecticAdjoint E‖ ≤ ‖A‖^2*‖D‖*‖E‖ :=
    (pulseBendNormMulFour A X D (symplecticAdjoint E)).trans_eq
      (by rw [hX, stationPulseSharpNorm E]; ring)
  calc
    _ ≤ (‖D * (X * E) * X‖ + ‖A * (symplecticAdjoint D * E) * X‖) +
        ‖A * (X * D) * symplecticAdjoint E‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖A‖^2*‖D‖*‖E‖ + ‖A‖^2*‖D‖*‖E‖) + ‖A‖^2*‖D‖*‖E‖ :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

theorem stationPulseBend_change (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖stationPulseBend A D - stationPulseBend A E‖ ≤
      2*‖A‖^2*(‖D‖ + ‖E‖)*‖D-E‖ := by
  have hDiff : stationPulseBend A D - stationPulseBend A E =
      (-(1/2):ℝ) • (pulseBendPair A (D-E) D + pulseBendPair A E (D-E)) := by
    change (-(1/2):ℝ) • pulseBendPair A D D - (-(1/2):ℝ) • pulseBendPair A E E = _
    rw [← smul_sub]
    congr 1
    simp only [pulseBendPair, pulseSharpSub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hDiff, norm_smul]
  norm_num [Real.norm_eq_abs]
  calc
    _ ≤ (1/2:ℝ) * (‖pulseBendPair A (D-E) D‖ + ‖pulseBendPair A E (D-E)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/2:ℝ) * (3*‖A‖^2*‖D-E‖*‖D‖ + 3*‖A‖^2*‖E‖*‖D-E‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (pulseBendPairNorm A (D-E) D) (pulseBendPairNorm A E (D-E))) (by norm_num)
    _ = (3/2:ℝ) * (‖A‖^2*(‖D‖ + ‖E‖)*‖D-E‖) := by ring
    _ ≤ _ := by
      rw [mul_assoc 2, mul_assoc 2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem stationPulseBend_smul (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ) (s : ℝ) :
    stationPulseBend A (s • D) = s^2 • stationPulseBend A D := by
  simp only [stationPulseBend, pulseSharpSmul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  module

end QG.Scalar.Measurements.Stations
