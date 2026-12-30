import QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
import QG.Scalar.Measurements.Stations.Readout.StationRowLower
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

open private pulseSharpSub pulseSharpSharp pulseSymplecticNorm_le_one
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationHilbertSchmidt_nonneg stationHilbertSchmidt_transpose
  from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal

set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

open scoped Matrix.Norms.Frobenius in
private theorem stationRowSolve_hs_add (A B : Matrix α β ℝ) :
    stationHilbertSchmidt (A + B) ≤ stationHilbertSchmidt A + stationHilbertSchmidt B :=
  norm_add_le A B

open scoped Matrix.Norms.Frobenius in
private theorem stationRowSolve_hs_sub (A B : Matrix α β ℝ) :
    stationHilbertSchmidt (A - B) ≤ stationHilbertSchmidt A + stationHilbertSchmidt B :=
  norm_sub_le A B

open scoped Matrix.Norms.L2Operator

private theorem stationRowSolve_sharpHS_le (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    stationHilbertSchmidt (symplecticAdjoint A) ≤ stationHilbertSchmidt A := by
  have hJ (ι : Type) [Fintype ι] : ‖-symplecticMatrix ι‖ ≤ 1 := by
    rw [norm_neg]
    exact pulseSymplecticNorm_le_one ι
  change stationHilbertSchmidt ((-symplecticMatrix β) * Aᵀ * symplecticMatrix α) ≤ _
  calc
    _ ≤ stationHilbertSchmidt (-symplecticMatrix β * Aᵀ) * ‖symplecticMatrix α‖ :=
      (stationRowIdeal _ _).2
    _ ≤ stationHilbertSchmidt (-symplecticMatrix β * Aᵀ) :=
      mul_le_of_le_one_right (stationHilbertSchmidt_nonneg _) (pulseSymplecticNorm_le_one α)
    _ ≤ ‖-symplecticMatrix β‖ * stationHilbertSchmidt Aᵀ := (stationRowIdeal _ _).1
    _ ≤ stationHilbertSchmidt A := by
      rw [stationHilbertSchmidt_transpose]
      exact mul_le_of_le_one_left (stationHilbertSchmidt_nonneg _) (hJ β)

/-- Symplectic adjunction preserves the Hilbert–Schmidt norm on rectangular real matrices. -/
theorem stationRowSolve_sharpHS (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    stationHilbertSchmidt (symplecticAdjoint A) = stationHilbertSchmidt A := by
  refine le_antisymm (stationRowSolve_sharpHS_le A) ?_
  simpa only [pulseSharpSharp] using stationRowSolve_sharpHS_le (symplecticAdjoint A)

/-- A perturbation of the identity of norm at most one half has inverse norm at most two. -/
theorem stationRowSolve_inverse [DecidableEq α] (D : Matrix α α ℝ) (hD : ‖D‖ ≤ 1/2) :
    IsUnit (1 + D) ∧ ‖(1 + D)⁻¹‖ ≤ 2 := by
  have hUnit : IsUnit (1 + D) := by
    have hSmall : ‖-D‖ < 1 := by
      rw [norm_neg]
      exact hD.trans_lt (by norm_num)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hSmall
  let P := (1 + D)⁻¹
  have hOne : ‖(1 : Matrix α α ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hP : (1 + D) * P = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hLinear : P = 1 - D * P := by
    rw [Matrix.add_mul, Matrix.one_mul] at hP
    exact eq_sub_of_add_eq hP
  have hBound : ‖P‖ ≤ 1 + ‖D‖ * ‖P‖ := calc
    _ = ‖(1 : Matrix α α ℝ) - D * P‖ := congrArg norm hLinear
    _ ≤ ‖(1 : Matrix α α ℝ)‖ + ‖D * P‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hOne (Matrix.l2_opNorm_mul _ _)
  refine ⟨hUnit, ?_⟩
  change ‖P‖ ≤ 2
  linarith only [hBound, mul_le_mul_of_nonneg_right hD (norm_nonneg P)]

/-- The lower row blocks inherit the Gram defect bounds and give a stable triangular solve. -/
theorem stationRowSolve (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (h : symplecticAdjoint A * A = 1)
    {M δ : ℝ} (ha : ‖A‖ ≤ M) (hg : ‖G‖ ≤ M) (hd : ‖G - A‖ ≤ δ)
    (r : AxisIndex β → ℕ) (k : ℕ) (hr : ∀ i, r i < 2^k) :
    let D := stationRowLower r (symplecticAdjoint G * G - 1)
    ‖D‖ ≤ (k:ℝ) * (2 * M * δ) ∧
    stationHilbertSchmidt D ≤ 2 * M * stationHilbertSchmidt (G - A) ∧
    ((k:ℝ) * (2 * M * δ) ≤ 1/2 → IsUnit (1 + D) ∧ ‖(1 + D)⁻¹‖ ≤ 2) := by
  intro D
  let Δ := G - A
  let L := symplecticAdjoint Δ * G
  let R := symplecticAdjoint A * Δ
  have hGram : symplecticAdjoint G * G - 1 = L + R := by
    simp only [L, R, Δ, pulseSharpSub, Matrix.sub_mul, Matrix.mul_sub, h]
    abel
  have hD : D = stationRowLower r (L + R) := congrArg (stationRowLower r) hGram
  have hM : 0 ≤ M := (norm_nonneg A).trans ha
  have hLeft : ‖L‖ ≤ δ * M := by
    calc
      _ ≤ ‖symplecticAdjoint Δ‖ * ‖G‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by
        rw [stationPulseSharpNorm]
        exact mul_le_mul hd hg (norm_nonneg _) ((norm_nonneg _).trans hd)
  have hRight : ‖R‖ ≤ M * δ := by
    calc
      _ ≤ ‖symplecticAdjoint A‖ * ‖Δ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by
        rw [stationPulseSharpNorm]
        exact mul_le_mul ha hd (norm_nonneg _) hM
  have hLeftHS : stationHilbertSchmidt L ≤ stationHilbertSchmidt Δ * M := by
    calc
      _ ≤ stationHilbertSchmidt (symplecticAdjoint Δ) * ‖G‖ := (stationRowIdeal _ _).2
      _ ≤ _ := by
        rw [stationRowSolve_sharpHS]
        exact mul_le_mul_of_nonneg_left hg (stationHilbertSchmidt_nonneg _)
  have hRightHS : stationHilbertSchmidt R ≤ M * stationHilbertSchmidt Δ := by
    calc
      _ ≤ ‖symplecticAdjoint A‖ * stationHilbertSchmidt Δ := (stationRowIdeal _ _).1
      _ ≤ _ := by
        rw [stationPulseSharpNorm]
        exact mul_le_mul_of_nonneg_right ha (stationHilbertSchmidt_nonneg _)
  have hLower := stationRowLower_cost r (L + R) k hr
  have hOp : ‖D‖ ≤ (k:ℝ) * (2 * M * δ) := by
    rw [hD]
    apply hLower.1.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact ((norm_add_le _ _).trans (add_le_add hLeft hRight)).trans_eq (by ring)
  have hHS : stationHilbertSchmidt D ≤ 2 * M * stationHilbertSchmidt Δ := by
    rw [hD]
    exact (hLower.2.trans ((stationRowSolve_hs_add _ _).trans (add_le_add hLeftHS hRightHS))).trans_eq
      (by ring)
  exact ⟨hOp, hHS, fun hb => stationRowSolve_inverse D (hOp.trans hb)⟩

/-- The triangular solve controls the two output errors in operator and Hilbert–Schmidt norm. -/
theorem stationRowSolve_outputs (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (D : Matrix (AxisIndex β) (AxisIndex β) ℝ)
    (h : IsUnit (1 + D)) (hi : ‖(1 + D)⁻¹‖ ≤ 2)
    (x : Matrix (AxisIndex α) γ ℝ) (z : Matrix (AxisIndex β) γ ℝ) :
    let y₀ := symplecticAdjoint A * x
    let y := (1 + D)⁻¹ * (symplecticAdjoint G * x + D * z)
    let E := (x + G * (z - y)) - (x + A * (z - y₀))
    (1 + D) * y = symplecticAdjoint G * x + D * z ∧
    ‖y - y₀‖ ≤ 2 * (‖G - A‖ * ‖x‖ + ‖D‖ * ‖z - y₀‖) ∧
    ‖E‖ ≤ ‖G - A‖ * ‖z - y₀‖ + ‖G‖ * ‖y - y₀‖ ∧
    stationHilbertSchmidt (y - y₀) ≤ 2 * (stationHilbertSchmidt (G - A) * ‖x‖ +
      stationHilbertSchmidt D * ‖z - y₀‖) ∧
    stationHilbertSchmidt E ≤ stationHilbertSchmidt (G - A) * ‖z - y₀‖ +
      ‖G‖ * stationHilbertSchmidt (y - y₀) := by
  intro y₀ y E
  let P := (1 + D)⁻¹
  let Δ := G - A
  let S := symplecticAdjoint Δ * x + D * (z - y₀)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hLeft : P * (1 + D) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hRight : (1 + D) * P = 1 := Matrix.mul_nonsing_inv _ hdet
  have hy : (1 + D) * y = symplecticAdjoint G * x + D * z := by
    dsimp only [y]
    rw [← Matrix.mul_assoc, hRight, Matrix.one_mul]
  have hy₀ : y₀ = P * ((1 + D) * y₀) := by
    rw [← Matrix.mul_assoc, hLeft, Matrix.one_mul]
  have hyDiff : y - y₀ = P * S := by
    calc
      _ = P * ((symplecticAdjoint G * x + D * z) - (1 + D) * y₀) := by
        rw [Matrix.mul_sub, ← hy₀]
      _ = _ := by
        congr 1
        simp only [S, Δ, pulseSharpSub, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.mul_sub, y₀]
        abel
  have hEDiff : E = Δ * (z - y₀) - G * (y - y₀) := by
    simp only [E, Δ, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hS : ‖S‖ ≤ ‖Δ‖ * ‖x‖ + ‖D‖ * ‖z - y₀‖ := by
    calc
      _ ≤ ‖symplecticAdjoint Δ * x‖ + ‖D * (z - y₀)‖ := norm_add_le _ _
      _ ≤ ‖symplecticAdjoint Δ‖ * ‖x‖ + ‖D‖ * ‖z - y₀‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = _ := by rw [stationPulseSharpNorm]
  have hSHS : stationHilbertSchmidt S ≤ stationHilbertSchmidt Δ * ‖x‖ +
      stationHilbertSchmidt D * ‖z - y₀‖ := by
    calc
      _ ≤ stationHilbertSchmidt (symplecticAdjoint Δ * x) +
          stationHilbertSchmidt (D * (z - y₀)) := stationRowSolve_hs_add _ _
      _ ≤ stationHilbertSchmidt (symplecticAdjoint Δ) * ‖x‖ +
          stationHilbertSchmidt D * ‖z - y₀‖ :=
        add_le_add (stationRowIdeal _ _).2 (stationRowIdeal _ _).2
      _ = _ := by rw [stationRowSolve_sharpHS]
  refine ⟨hy, ?_, ?_, ?_, ?_⟩
  · rw [hyDiff]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hi hS (norm_nonneg _) (by norm_num))
  · rw [hEDiff]
    exact (norm_sub_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
  · rw [hyDiff]
    exact (stationRowIdeal _ _).1.trans
      (mul_le_mul hi hSHS (stationHilbertSchmidt_nonneg _) (by norm_num))
  · rw [hEDiff]
    exact (stationRowSolve_hs_sub _ _).trans
      (add_le_add (stationRowIdeal _ _).2 (stationRowIdeal _ _).1)

end QG.Scalar.Measurements.Stations
