import QG.Scalar.Measurements.Stations.Pulses.StationPortAlgebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β]

private theorem pulseSharpAdd (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    symplecticAdjoint (A + B) = symplecticAdjoint A + symplecticAdjoint B := by
  simp only [symplecticAdjoint, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

private theorem pulseSharpSub (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    symplecticAdjoint (A - B) = symplecticAdjoint A - symplecticAdjoint B := by
  simp only [symplecticAdjoint, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

private theorem pulseSharpSmul (r : ℝ) (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    symplecticAdjoint (r • A) = r • symplecticAdjoint A := by
  simp only [symplecticAdjoint, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem pulseSharpMul {γ : Type} [Fintype γ]
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) (B : Matrix (AxisIndex β) (AxisIndex γ) ℝ) :
    symplecticAdjoint (A * B) = symplecticAdjoint B * symplecticAdjoint A := by
  simp only [symplecticAdjoint, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (symplecticMatrix β) (-symplecticMatrix β), Matrix.mul_neg,
    station_symplectic_sq, neg_neg, Matrix.one_mul]

private theorem pulseSharpSharp (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    symplecticAdjoint (symplecticAdjoint A) = A := by
  simp only [symplecticAdjoint, Matrix.transpose_mul, Matrix.transpose_neg,
    Matrix.transpose_transpose, station_symplectic_transpose, neg_neg]
  calc
    _ = ((-symplecticMatrix α) * (-symplecticMatrix α)) *
        (A * (symplecticMatrix β * symplecticMatrix β)) := by
      simp only [Matrix.mul_assoc]
    _ = A := by
      simp only [neg_mul_neg, station_symplectic_sq, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_one, Matrix.one_mul, neg_neg]

def stationPulseMidGenerator (R Δ : Matrix (AxisIndex α) (AxisIndex β) ℝ) :=
  let L := (symplecticAdjoint R * R)⁻¹ * symplecticAdjoint R
  Δ * L - symplecticAdjoint (Δ * L) - symplecticAdjoint L * (symplecticAdjoint R * Δ) * L

/-- The midpoint Gram and the skew generator that carries the midpoint to the difference. -/
theorem stationPulseMidpoint (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1) :
    let R := (1/2:ℝ) • (A+B)
    let Δ := B-A
    let K := stationPulseMidGenerator R Δ
    symplecticAdjoint R * R = 1 - (1/4:ℝ) • (symplecticAdjoint Δ * Δ) ∧
    (IsUnit (symplecticAdjoint R * R) →
      symplecticAdjoint K = -K ∧ K * R = Δ) := by
  intro R Δ K
  constructor
  · simp only [R, Δ, pulseSharpSmul, pulseSharpAdd, pulseSharpSub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hA, hB]
    module
  · intro hUnit
    let L := (symplecticAdjoint R * R)⁻¹ * symplecticAdjoint R
    let T := symplecticAdjoint R * Δ
    have hLR : L * R = 1 := by
      dsimp only [L]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]
    have hCross : symplecticAdjoint Δ * R = -T := by
      simp only [R, Δ, T, pulseSharpSmul, pulseSharpAdd, pulseSharpSub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hA, hB]
      module
    have hT : symplecticAdjoint T = -T := by
      dsimp only [T]
      rw [pulseSharpMul, pulseSharpSharp, hCross]
    have hCorrection : symplecticAdjoint (symplecticAdjoint L * T * L) =
        -(symplecticAdjoint L * T * L) := by
      rw [pulseSharpMul (symplecticAdjoint L * T) L, pulseSharpMul (symplecticAdjoint L) T,
        pulseSharpSharp L, hT]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    have hK : K = Δ * L - symplecticAdjoint (Δ * L) - symplecticAdjoint L * T * L := rfl
    constructor
    · rw [hK, pulseSharpSub, pulseSharpSub, pulseSharpSharp, hCorrection]
      abel
    · rw [hK, Matrix.sub_mul, Matrix.sub_mul, pulseSharpMul,
        Matrix.mul_assoc Δ L R, hLR, Matrix.mul_one,
        Matrix.mul_assoc (symplecticAdjoint L) (symplecticAdjoint Δ) R, hCross,
        Matrix.mul_assoc (symplecticAdjoint L * T) L R, hLR, Matrix.mul_one, Matrix.mul_neg]
      abel

private theorem pulseSymplecticNorm_le_one (ι : Type) [Fintype ι] : ‖symplecticMatrix ι‖ ≤ 1 := by
  have hSquare : ‖symplecticMatrix ι‖ ^ 2 = ‖(1 : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, station_symplectic_transpose,
      Matrix.neg_mul, station_symplectic_sq, neg_neg]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [hSquare, one_pow, Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private theorem pulseSharpNorm_le (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖symplecticAdjoint A‖ ≤ ‖A‖ := by
  have hTranspose : ‖A.transpose‖ = ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  change ‖-symplecticMatrix β * A.transpose * symplecticMatrix α‖ ≤ _
  calc
    _ ≤ ‖-symplecticMatrix β * A.transpose‖ * ‖symplecticMatrix α‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖-symplecticMatrix β‖ * ‖A.transpose‖) * ‖symplecticMatrix α‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖symplecticMatrix β‖ * ‖A‖) * ‖symplecticMatrix α‖ := by rw [norm_neg, hTranspose]
    _ ≤ (1 * ‖A‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pulseSymplecticNorm_le_one β) (norm_nonneg _))
        (pulseSymplecticNorm_le_one α) (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul, mul_one]

theorem stationPulseSharpNorm (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    ‖symplecticAdjoint A‖ = ‖A‖ := by
  refine le_antisymm (pulseSharpNorm_le A) ?_
  simpa only [pulseSharpSharp] using pulseSharpNorm_le (symplecticAdjoint A)

end QG.Scalar.Measurements.Stations
