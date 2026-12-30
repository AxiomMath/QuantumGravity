import QG.Scalar.Measurements.Stations.Readout.StationRowLog
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCoefficient

/-! Relative logarithms and their quadratic coefficients on the joined axes. -/

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpMul pulseSharpSharp pulseSymplecticNorm_le_one
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationHilbertSchmidt_nonneg
  from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal

set_option autoImplicit false

/-- The relative symplectic map has a real quadratic coefficient with
dimension-independent operator and Hilbert–Schmidt estimates. -/
theorem stationRowRelative {γ : Type} [Fintype γ]
    (V W : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
    (hV : symplecticAdjoint V * V = 1) (hW : symplecticAdjoint W * W = 1)
    (hsmall : ‖V-W‖ * ‖W‖ ≤ 1/8) :
    ∃ K : Matrix (AxisIndex γ) (AxisIndex γ) ℝ,
      symplecticAdjoint K = -K ∧ NormedSpace.exp K * W = V ∧
      let A := stationPulseCoefficient K
      Aᵀ = A ∧ (-4:ℝ) • (A * symplecticMatrix γ) = -K ∧
      ‖A‖ ≤ ‖V-W‖ * ‖W‖ ∧
      stationHilbertSchmidt A ≤ stationHilbertSchmidt (V-W) * ‖W‖ := by
  let S := V * symplecticAdjoint W
  have hWi : W * symplecticAdjoint W = 1 := mul_eq_one_comm.mp hW
  have hS : symplecticAdjoint S * S = 1 := calc
    _ = W * (symplecticAdjoint V * V) * symplecticAdjoint W := by
      simp only [S, pulseSharpMul, pulseSharpSharp, Matrix.mul_assoc]
    _ = 1 := by rw [hV, mul_one, hWi]
  have hDiff : S - 1 = (V-W) * symplecticAdjoint W := by
    rw [Matrix.sub_mul, hWi]
  have hDiffOp : ‖S-1‖ ≤ ‖V-W‖ * ‖W‖ := by
    rw [hDiff, ← stationPulseSharpNorm W]
    exact norm_mul_le _ _
  have hDiffHS : stationHilbertSchmidt (S-1) ≤ stationHilbertSchmidt (V-W) * ‖W‖ := by
    rw [hDiff, ← stationPulseSharpNorm W]
    exact (stationRowIdeal _ _).2
  obtain ⟨K, hK, hExp, hKOp, hKHS⟩ := stationRowLog S hS (hDiffOp.trans hsmall)
  obtain ⟨hSym, hGenerator, _, hAOp⟩ := stationPulseCoefficient_data K hK
  have hAct : NormedSpace.exp K * W = V := by
    rw [hExp]
    change (V * symplecticAdjoint W) * W = V
    rw [Matrix.mul_assoc, hW, mul_one]
  refine ⟨K, hK, hAct, hSym, hGenerator, ?_, ?_⟩
  · calc
      ‖stationPulseCoefficient K‖ ≤ (1/4)*‖K‖ := hAOp
      _ ≤ (1/4)*(4*‖S-1‖) := mul_le_mul_of_nonneg_left hKOp (by norm_num)
      _ = ‖S-1‖ := by ring
      _ ≤ ‖V-W‖ * ‖W‖ := hDiffOp
  · let J := -symplecticMatrix γ
    have hJ : ‖J‖ ≤ 1 := by
      simpa only [J, norm_neg] using pulseSymplecticNorm_le_one γ
    have hScale : stationHilbertSchmidt (stationPulseCoefficient K) =
        (1/4:ℝ) * stationHilbertSchmidt (K * J) := by
      open scoped Matrix.Norms.Frobenius in
      simp [stationPulseCoefficient, J, stationHilbertSchmidt, norm_smul]
    have hKJ : stationHilbertSchmidt (K * J) ≤ stationHilbertSchmidt K :=
      (stationRowIdeal K J).2.trans
        (mul_le_of_le_one_right (stationHilbertSchmidt_nonneg _) hJ)
    calc
      stationHilbertSchmidt (stationPulseCoefficient K) =
          (1/4:ℝ) * stationHilbertSchmidt (K * J) := hScale
      _ ≤ (1/4:ℝ) * stationHilbertSchmidt K := mul_le_mul_of_nonneg_left hKJ (by norm_num)
      _ ≤ (1/4:ℝ) * (4 * stationHilbertSchmidt (S-1)) :=
        mul_le_mul_of_nonneg_left hKHS (by norm_num)
      _ = stationHilbertSchmidt (S-1) := by ring
      _ ≤ stationHilbertSchmidt (V-W) * ‖W‖ := hDiffHS

end QG.Scalar.Measurements.Stations
