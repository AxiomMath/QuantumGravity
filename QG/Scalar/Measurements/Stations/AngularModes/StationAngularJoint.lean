import QG.Scalar.Measurements.Stations.AngularModes.StationAngularBlock
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCorrect
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularEntries

/-! Joint normalization of the bands of a coercive angular Gram matrix. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Normalize a Gram matrix with small entries between bands. The same correction
inherits every uniform bound on the original entries between bands. -/
theorem stationAngularJoint {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (G : Matrix (ι × κ) (ι × κ) ℝ) (hG : Gᵀ = G)
    {c ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε)
    (h : ∀ a : ι × κ → ℝ, c * (∑ i, (a i)^2) ≤ ∑ i, a i * G.mulVec a i)
    (hE : ∀ i j, i.2 ≠ j.2 → |G i j| ≤ ε)
    (hSmall : ((Real.sqrt c)⁻¹)^2 * ((Fintype.card (ι × κ) : ℝ)^2 * ε) ≤ 1/16) :
    ∃ R : Matrix (ι × κ) (ι × κ) ℝ, Rᵀ * G * R = 1 ∧ ‖R‖ ≤ 2 * (Real.sqrt c)⁻¹ ∧
      ∀ δ ≥ (0:ℝ), (∀ i j, i.2 ≠ j.2 → |G i j| ≤ δ) → ∀ i j, i.2 ≠ j.2 → |R i j| ≤
        2 * ((Real.sqrt c)⁻¹)^3 * ((Fintype.card (ι × κ) : ℝ)^2 * δ) := by
  obtain ⟨B, hOff, hB, hBNorm⟩ := stationAngularBlock G hG hc h
  let D := G - stationBandDiagonal G
  let E := Bᵀ * D * B
  let s := (Real.sqrt c)⁻¹
  let n : ℝ := Fintype.card (ι × κ)
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg c)
  have hBand : (stationBandDiagonal G)ᵀ = stationBandDiagonal G := by
    ext i j
    have hji : G j i = G i j :=
      congrArg (fun A : Matrix (ι × κ) (ι × κ) ℝ => A i j) hG
    by_cases hij : i.2 = j.2
    · simpa only [Matrix.transpose_apply, stationBandDiagonal, Matrix.of_apply,
        ite_eq_left hij, ite_eq_left hij.symm] using hji
    · simp only [Matrix.transpose_apply, stationBandDiagonal, Matrix.of_apply,
        ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hESymm : Eᵀ = E := by
    simp only [E, D, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
      hG, hBand, mul_assoc]
  have hBTNorm : ‖Bᵀ‖ = ‖B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  have hENorm {δ : ℝ} (hδ : 0 ≤ δ) (hδG : ∀ i j, i.2 ≠ j.2 → |G i j| ≤ δ) :
      ‖E‖ ≤ s^2 * (n^2 * δ) := by
    have hDNorm : ‖D‖ ≤ n^2 * δ := by
      apply stationAngularEntries D hδ
      intro i j
      by_cases hij : i.2 = j.2
      · simpa [D, stationBandDiagonal, hij] using hδ
      · simpa [D, stationBandDiagonal, hij] using hδG i j hij
    calc
      ‖E‖ ≤ ‖Bᵀ * D‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ (‖Bᵀ‖ * ‖D‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B‖^2 * ‖D‖ := by
        rw [hBTNorm]
        ring
      _ ≤ s^2 * (n^2 * δ) := by
        gcongr
  have hESmall : ‖E‖ ≤ 1/16 := (hENorm he hE).trans hSmall
  obtain ⟨C, hC, hCDiff⟩ := stationAngularCorrect E hESymm hESmall
  have hNormalize : Bᵀ * G * B = 1 + E := by
    calc
      Bᵀ * G * B = Bᵀ * stationBandDiagonal G * B + E := by
        dsimp only [E, D]
        noncomm_ring
      _ = 1 + E := by rw [hB]
  have hOne : ‖(1 : Matrix (ι × κ) (ι × κ) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hCNorm : ‖C‖ ≤ 2 := (norm_le_insert' C 1).trans (by linarith)
  refine ⟨B * C, ?_, ?_, ?_⟩
  · calc
      (B * C)ᵀ * G * (B * C) = Cᵀ * (Bᵀ * G * B) * C := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = 1 := by rw [hNormalize, hC]
  · calc
      ‖B * C‖ ≤ ‖B‖ * ‖C‖ := norm_mul_le _ _
      _ ≤ s * 2 := mul_le_mul hBNorm hCNorm (norm_nonneg _) hs
      _ = 2 * s := mul_comm _ _
  · intro δ hδ hδG i j hij
    have hEntry : (B * (C - 1)) i j = (B * C) i j := by
      rw [mul_sub, mul_one, Matrix.sub_apply, hOff i j hij, sub_zero]
    calc
      |(B * C) i j| = |(B * (C - 1)) i j| := by rw [hEntry]
      _ ≤ ‖B * (C - 1)‖ := stationAngularEntry _ i j
      _ ≤ ‖B‖ * ‖C - 1‖ := norm_mul_le _ _
      _ ≤ s * (2 * ‖E‖) := mul_le_mul hBNorm hCDiff (norm_nonneg _) hs
      _ ≤ s * (2 * (s^2 * (n^2 * δ))) := by
        gcongr
        exact hENorm hδ hδG
      _ = 2 * s^3 * (n^2 * δ) := by ring

end QG.Scalar.Measurements.Stations
