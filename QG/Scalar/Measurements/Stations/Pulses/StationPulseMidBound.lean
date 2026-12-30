import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private pulseSharpSub pulseSharpMul pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α β : Type} [Fintype α] [Fintype β]

private theorem pulseMidNormMulThree {m n p q : Type}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (C : Matrix p q ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

def stationPulseJet (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ) :=
  let X := symplecticAdjoint A
  D * X - A * symplecticAdjoint D - A * (X * D) * X

/-- Uniform operator norm bounds for the midpoint generator and its cubic error. -/
theorem stationPulseMidBound (R Δ : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (h : symplecticAdjoint R * R = 1 - (1/4:ℝ) • (symplecticAdjoint Δ * Δ))
    {M : ℝ} (hM : 1 ≤ M) (hR : ‖R‖ ≤ M) (hd : ‖Δ‖ ≤ 1) :
    let K := stationPulseMidGenerator R Δ
    IsUnit (symplecticAdjoint R * R) ∧ ‖K‖ ≤ 8*M^3*‖Δ‖ ∧
      ‖K - stationPulseJet R Δ‖ ≤ 5*M^3*‖Δ‖^3 := by
  intro K
  let X := symplecticAdjoint R
  let Q := (1/4:ℝ) • (symplecticAdjoint Δ * Δ)
  let P := (X * R)⁻¹
  let L := P * X
  let T := X * Δ
  let E := L - X
  let d := ‖Δ‖
  have hd₀ : 0 ≤ d := norm_nonneg Δ
  have hM₀ := zero_le_one.trans hM
  have hM₃ : M ≤ M^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (by decide : 1 ≤ 3)
  have hGram : X * R = 1 - Q := h
  have hQ : ‖Q‖ ≤ (1/4:ℝ)*d^2 := by
    dsimp only [Q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [stationPulseSharpNorm, pow_two, d] using
      Matrix.l2_opNorm_mul (symplecticAdjoint Δ) Δ
  have hQhalf : ‖Q‖ ≤ 1/2 := hQ.trans (by
    linarith only [(sq_le_sq₀ hd₀ zero_le_one).mpr hd])
  have hUnit : IsUnit (X * R) := by
    rw [hGram]
    exact isUnit_one_sub_of_norm_lt_one (hQhalf.trans_lt (by norm_num))
  have hP : (1-Q) * P = 1 := by
    rw [← hGram]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hOne : ‖(1 : Matrix (AxisIndex β) (AxisIndex β) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hPnorm : ‖P‖ ≤ 2 := by
    have hLinear : P = 1 + Q * P := by
      rw [Matrix.sub_mul, Matrix.one_mul] at hP
      exact sub_eq_iff_eq_add.mp hP
    have hBound : ‖P‖ ≤ 1 + ‖Q‖ * ‖P‖ := calc
      _ = ‖(1 : Matrix (AxisIndex β) (AxisIndex β) ℝ) + Q * P‖ := congrArg norm hLinear
      _ ≤ ‖(1 : Matrix (AxisIndex β) (AxisIndex β) ℝ)‖ + ‖Q * P‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hOne (Matrix.l2_opNorm_mul _ _)
    linarith only [hBound, mul_le_mul_of_nonneg_right hQhalf (norm_nonneg P)]
  have hX : ‖X‖ ≤ M := by
    simpa only [X, stationPulseSharpNorm] using hR
  have hL : ‖L‖ ≤ 2*M := (Matrix.l2_opNorm_mul P X).trans
    (mul_le_mul hPnorm hX (norm_nonneg _) (by norm_num))
  have hT : ‖T‖ ≤ M*d := (Matrix.l2_opNorm_mul X Δ).trans
    (mul_le_mul_of_nonneg_right hX hd₀)
  have hQL : E = Q * L := by
    have hLX : (1-Q) * L = X := by
      dsimp only [L]
      rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul] at hLX
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hLX).trans (add_comm _ _))
  have hE : ‖E‖ ≤ M*d^2 := by
    rw [hQL]
    calc
      _ ≤ ‖Q‖ * ‖L‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ((1/4:ℝ)*d^2)*(2*M) := mul_le_mul hQ hL (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hM₀ (sq_nonneg d)]
  refine ⟨hUnit, ?_, ?_⟩
  · change ‖Δ * L - symplecticAdjoint (Δ * L) - symplecticAdjoint L * T * L‖ ≤ 8*M^3*d
    have hDeltaL : ‖Δ * L‖ ≤ d*(2*M) := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hL hd₀)
    have hLSharp : ‖symplecticAdjoint L‖ ≤ 2*M := (stationPulseSharpNorm L).trans_le hL
    have hCorrection : ‖symplecticAdjoint L * T * L‖ ≤ (2*M)*(M*d)*(2*M) := by
      refine (pulseMidNormMulThree (symplecticAdjoint L) T L).trans ?_
      exact mul_le_mul (mul_le_mul hLSharp hT (norm_nonneg _) (by positivity)) hL
        (norm_nonneg _) (by positivity)
    calc
      _ ≤ (‖Δ * L‖ + ‖symplecticAdjoint (Δ * L)‖) + ‖symplecticAdjoint L * T * L‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (d*(2*M) + d*(2*M)) + (2*M)*(M*d)*(2*M) := by
        rw [stationPulseSharpNorm (Δ * L)]
        exact add_le_add (add_le_add hDeltaL hDeltaL) hCorrection
      _ = (4*M+4*M^3)*d := by ring
      _ ≤ (4*M^3+4*M^3)*d :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hM₃ (by norm_num)) le_rfl) hd₀
      _ = _ := by ring
  · have hSharpX : symplecticAdjoint X = R := pulseSharpSharp R
    have hDiff : K - stationPulseJet R Δ =
        Δ * E - symplecticAdjoint (Δ * E) - (symplecticAdjoint E * T * L + R * T * E) := by
      change (Δ * L - symplecticAdjoint (Δ * L) - symplecticAdjoint L * T * L) -
        (Δ * X - R * symplecticAdjoint Δ - R * T * X) = _
      simp only [E, pulseSharpSub, Matrix.mul_sub, Matrix.sub_mul, pulseSharpMul, hSharpX]
      abel
    have hDeltaE : ‖Δ * E‖ ≤ d*(M*d^2) := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hE hd₀)
    have hESharp : ‖symplecticAdjoint E‖ ≤ M*d^2 := (stationPulseSharpNorm E).trans_le hE
    have hLeftDiff : ‖symplecticAdjoint E * T * L‖ ≤ (M*d^2)*(M*d)*(2*M) := by
      refine (pulseMidNormMulThree (symplecticAdjoint E) T L).trans ?_
      exact mul_le_mul (mul_le_mul hESharp hT (norm_nonneg _) (by positivity)) hL
        (norm_nonneg _) (by positivity)
    have hRightDiff : ‖R * T * E‖ ≤ M*(M*d)*(M*d^2) := by
      refine (pulseMidNormMulThree R T E).trans ?_
      exact mul_le_mul (mul_le_mul hR hT (norm_nonneg _) hM₀) hE
        (norm_nonneg _) (by positivity)
    rw [hDiff]
    calc
      _ ≤ (‖Δ * E‖ + ‖symplecticAdjoint (Δ * E)‖) + (‖symplecticAdjoint E * T * L‖ + ‖R * T * E‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
      _ ≤ (d*(M*d^2) + d*(M*d^2)) + ((M*d^2)*(M*d)*(2*M) + M*(M*d)*(M*d^2)) := by
        rw [stationPulseSharpNorm (Δ * E)]
        exact add_le_add (add_le_add hDeltaE hDeltaE) (add_le_add hLeftDiff hRightDiff)
      _ = (2*M+3*M^3)*d^3 := by ring
      _ ≤ (2*M^3+3*M^3)*d^3 :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hM₃ (by norm_num)) le_rfl) (pow_nonneg hd₀ _)
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
