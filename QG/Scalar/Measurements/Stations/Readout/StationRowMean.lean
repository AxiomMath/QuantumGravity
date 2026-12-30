import QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRank
import QG.Scalar.Measurements.Stations.Pulses.StationPulseJetBound

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpSub from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private pulseMidNormMulThree from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidBound
open private pulseBendNormMulFour from QG.Scalar.Measurements.Stations.Pulses.StationPulseBend
open private stationPulseRank_sub from QG.Scalar.Measurements.Stations.Pulses.StationPulseRank

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α β : Type} [Fintype α] [Fintype β]

private theorem stationRowMean_transpose_norm (P : Matrix α β ℝ) : ‖Pᵀ‖ = ‖P‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose P

/-- Bounded pullbacks control the rank, norm and covariance trace of a pair of coefficients. -/
theorem stationRowMean (W : Matrix α α ℝ) (P Q : Matrix α β ℝ)
    (M N : Matrix β β ℝ) {A B C δ ε : ℝ} {d : ℕ}
    (hw : ‖W‖ ≤ A) (hp : ‖P‖ ≤ B) (hq : ‖Q‖ ≤ B)
    (hm : ‖M‖ ≤ C) (hn : ‖N‖ ≤ C)
    (hd : ‖P - Q‖ ≤ δ) (he : ‖M - N‖ ≤ ε) (hr : M.rank ≤ d) (hs : N.rank ≤ d) :
    let X := P * M * Pᵀ
    let Y := Q * N * Qᵀ
    X.rank ≤ d ∧ ‖X‖ ≤ B^2*C ∧
    ‖X - Y‖ ≤ 2*B*C*δ+B^2*ε ∧
    stationHilbertSchmidt X ≤ Real.sqrt d * (B^2*C) ∧
    |(X*W).trace| ≤ d*(B^2*C)*A ∧
    |(X*W).trace - (Y*W).trace| ≤ 2*d*(2*B*C*δ+B^2*ε)*A := by
  intro X Y
  have hA : 0 ≤ A := (norm_nonneg W).trans hw
  have hB : 0 ≤ B := (norm_nonneg P).trans hp
  have hC : 0 ≤ C := (norm_nonneg M).trans hm
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hd
  have hε : 0 ≤ ε := (norm_nonneg _).trans he
  have hpT : ‖Pᵀ‖ ≤ B := (stationRowMean_transpose_norm P).trans_le hp
  have hdT : ‖Pᵀ - Qᵀ‖ ≤ δ := by
    rw [← Matrix.transpose_sub, stationRowMean_transpose_norm]
    exact hd
  have hRank (U : Matrix α β ℝ) (V : Matrix β β ℝ) :
      (U * V * Uᵀ).rank ≤ V.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hX : X.rank ≤ d := (hRank P M).trans hr
  have hY : Y.rank ≤ d := (hRank Q N).trans hs
  have hRankDiff : (X - Y).rank ≤ 2*d :=
    ((stationPulseRank_sub X Y).trans (add_le_add hX hY)).trans_eq (by ring)
  have hNorm : ‖X‖ ≤ B^2*C := calc
    _ ≤ ‖P‖ * ‖M‖ * ‖Pᵀ‖ := pulseMidNormMulThree _ _ _
    _ ≤ B*C*B := by gcongr
    _ = _ := by ring
  have hPullDiff : X - Y =
      (P - Q) * M * Pᵀ + Q * (M - N) * Pᵀ + Q * N * (Pᵀ - Qᵀ) := by
    dsimp only [X, Y]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hDiff : ‖X - Y‖ ≤ 2*B*C*δ+B^2*ε := by
    rw [hPullDiff]
    calc
      _ ≤ ‖(P - Q) * M * Pᵀ‖ + ‖Q * (M - N) * Pᵀ‖ + ‖Q * N * (Pᵀ - Qᵀ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖P - Q‖ * ‖M‖ * ‖Pᵀ‖ + ‖Q‖ * ‖M - N‖ * ‖Pᵀ‖ + ‖Q‖ * ‖N‖ * ‖Pᵀ - Qᵀ‖ :=
        add_le_add (add_le_add (pulseMidNormMulThree _ _ _) (pulseMidNormMulThree _ _ _))
          (pulseMidNormMulThree _ _ _)
      _ ≤ δ*C*B + B*ε*B + B*C*δ := by gcongr
      _ = _ := by ring
  have hRankReal : (M.rank:ℝ) ≤ d := by exact_mod_cast hr
  have hMHS : stationHilbertSchmidt M ≤ Real.sqrt d * C :=
    (stationMomentRankCost M).trans
      (mul_le_mul (Real.sqrt_le_sqrt hRankReal) hm (norm_nonneg _) (Real.sqrt_nonneg _))
  have hHS : stationHilbertSchmidt X ≤ Real.sqrt d * (B^2*C) := calc
    _ ≤ stationHilbertSchmidt (P * M) * ‖Pᵀ‖ := (stationRowIdeal _ _).2
    _ ≤ (‖P‖ * stationHilbertSchmidt M) * ‖Pᵀ‖ :=
      mul_le_mul_of_nonneg_right (stationRowIdeal _ _).1 (norm_nonneg _)
    _ ≤ ‖P‖ * (Real.sqrt d * C) * ‖Pᵀ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMHS (norm_nonneg _)) (norm_nonneg _)
    _ ≤ B * (Real.sqrt d * C) * B := by gcongr
    _ = _ := by ring
  have hXReal : (X.rank:ℝ) ≤ d := by exact_mod_cast hX
  have hDiffReal : ((X - Y).rank:ℝ) ≤ 2*d := by exact_mod_cast hRankDiff
  have hTrace (U : Matrix α α ℝ) : |(U*W).trace| ≤ (U.rank:ℝ) * ‖U‖ * A := by
    have hProductRank : ((U * W).rank:ℝ) ≤ U.rank := by
      exact_mod_cast Matrix.rank_mul_le_left U W
    calc
      _ ≤ ((U * W).rank:ℝ) * ‖U * W‖ := stationMomentTraceCost _
      _ ≤ (U.rank:ℝ) * (‖U‖ * ‖W‖) :=
        mul_le_mul hProductRank (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  refine ⟨hX, hNorm, hDiff, hHS, ?_, ?_⟩
  · apply (hTrace X).trans
    gcongr
  · rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    apply (hTrace (X - Y)).trans
    gcongr

/-- The rate variation is linear, and each of the three frame factors varies in the cubic term. -/
theorem stationRowMean_jet (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    {M ω ξ ν : ℝ} (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (hd : ‖D‖ ≤ M*ω) (he : ‖E‖ ≤ M*ω) (hω : 0 ≤ ω)
    (hξ : ‖A - B‖ ≤ ξ) (hν : ‖D - E‖ ≤ ω*ν) :
    ‖stationPulseJet A D - stationPulseJet B E‖ ≤
      (2*M+3*M^3)*ω*ξ + (2*M+M^3)*ω*ν := by
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint B
  let Δ := A - B
  let T := X - Y
  let Z := symplecticAdjoint D
  have hM : 0 ≤ M := (norm_nonneg A).trans ha
  have hξ₀ : 0 ≤ ξ := (norm_nonneg _).trans hξ
  have hων : 0 ≤ ω*ν := (norm_nonneg _).trans hν
  have hX : ‖X‖ ≤ M := (stationPulseSharpNorm A).trans_le ha
  have hY : ‖Y‖ ≤ M := (stationPulseSharpNorm B).trans_le hb
  have hT : ‖T‖ ≤ ξ := by
    dsimp only [T, X, Y]
    rw [← pulseSharpSub, stationPulseSharpNorm]
    exact hξ
  have hZ : ‖Z‖ ≤ M*ω := (stationPulseSharpNorm D).trans_le hd
  have hCubicEq : A * (X * D) * X - B * (Y * D) * Y =
      Δ * (X * D) * X + B * (T * D) * X + B * (Y * D) * T := by
    simp only [Δ, T, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hCubic : ‖A * (X * D) * X - B * (Y * D) * Y‖ ≤ 3*M^3*ω*ξ := by
    rw [hCubicEq]
    calc
      _ ≤ ‖Δ * (X * D) * X‖ + ‖B * (T * D) * X‖ + ‖B * (Y * D) * T‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖Δ‖ * ‖X‖ * ‖D‖ * ‖X‖ + ‖B‖ * ‖T‖ * ‖D‖ * ‖X‖ +
          ‖B‖ * ‖Y‖ * ‖D‖ * ‖T‖ :=
        add_le_add (add_le_add (pulseBendNormMulFour _ _ _ _) (pulseBendNormMulFour _ _ _ _))
          (pulseBendNormMulFour _ _ _ _)
      _ ≤ ξ*M*(M*ω)*M + M*ξ*(M*ω)*M + M*M*(M*ω)*ξ := by gcongr
      _ = _ := by ring
  have hFrameEq : stationPulseJet A D - stationPulseJet B D =
      (D * T - Δ * Z) - (A * (X * D) * X - B * (Y * D) * Y) := by
    simp only [stationPulseJet, X, Y, Z, Δ, T, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hFrame : ‖stationPulseJet A D - stationPulseJet B D‖ ≤ (2*M+3*M^3)*ω*ξ := by
    rw [hFrameEq]
    calc
      _ ≤ (‖D * T‖ + ‖Δ * Z‖) + ‖A * (X * D) * X - B * (Y * D) * Y‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (‖D‖ * ‖T‖ + ‖Δ‖ * ‖Z‖) + 3*M^3*ω*ξ :=
        add_le_add (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)) hCubic
      _ ≤ ((M*ω)*ξ + ξ*(M*ω)) + 3*M^3*ω*ξ :=
        add_le_add (add_le_add (mul_le_mul hd hT (norm_nonneg _) ((norm_nonneg E).trans he))
          (mul_le_mul hξ hZ (norm_nonneg _) hξ₀)) le_rfl
      _ = _ := by ring
  have hRateEq : stationPulseJet B D - stationPulseJet B E = stationPulseJet B (D - E) := by
    simp only [stationPulseJet, pulseSharpSub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hRate : ‖stationPulseJet B D - stationPulseJet B E‖ ≤ (2*M+M^3)*ω*ν := by
    rw [hRateEq]
    calc
      _ ≤ (2*‖B‖ + ‖B‖^3) * ‖D - E‖ := stationPulseJet_bound _ _
      _ ≤ (2*M+M^3) * (ω*ν) := by gcongr
      _ = _ := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (stationPulseJet B D) _).trans
    (add_le_add hFrame hRate)

end QG.Scalar.Measurements.Stations
