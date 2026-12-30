import QG.Scalar.Measurements.Stations.Pulses.StationPulseRankLog
import QG.Scalar.Measurements.Stations.Pulses.StationPulseLog
import QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The midpoint logarithm transports the exact frames through a symplectic group. -/

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open private pulseSharpSmul from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false

variable {α β : Type} [Fintype α] [Fintype β]

theorem stationPulseExp (L : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hL : symplecticAdjoint L = -L) (t : ℝ) :
    symplecticAdjoint (NormedSpace.exp (t • L)) * NormedSpace.exp (t • L) = 1 := by
  let : NormedAlgebra ℚ (Matrix (AxisIndex α) (AxisIndex α) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let X := t • L
  let J := symplecticMatrix α
  have hAdj : symplecticAdjoint X = -X := by
    change symplecticAdjoint (t • L) = -(t • L)
    rw [pulseSharpSmul, hL, smul_neg]
  have hIntertwine : SemiconjBy (-J) X.transpose (-X) := by
    rw [← hAdj]
    exact (station_adjoint_mul_J X).symm
  have hExp : symplecticAdjoint (NormedSpace.exp X) * (-J) = NormedSpace.exp (-X) * (-J) := calc
    _ = (-J) * (NormedSpace.exp X).transpose := station_adjoint_mul_J _
    _ = _ := by
      rw [← Matrix.exp_transpose]
      exact hIntertwine.exp_right.eq
  have hCancel : (-J) * J = 1 := by
    rw [neg_mul, show J * J = -1 from station_symplectic_sq α, neg_neg]
  have hExpAdj : symplecticAdjoint (NormedSpace.exp X) = NormedSpace.exp (-X) := by
    have h := congrArg (· * J) hExp
    simpa only [mul_assoc, hCancel, mul_one] using h
  change symplecticAdjoint (NormedSpace.exp X) * NormedSpace.exp X = 1
  rw [hExpAdj, ← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem stationPulseCayley_rank (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1) :
    let R := (1/2:ℝ) • (A+B)
    let K := stationPulseMidGenerator R (B-A)
    IsUnit (symplecticAdjoint R * R) → ‖K‖ ≤ 1/2 →
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ ‖L - K‖ ≤ ‖K‖^3 ∧ L.rank ≤ K.rank ∧
      NormedSpace.exp L * A = B := by
  intro R K hGram hNorm
  obtain ⟨hK, hKR⟩ := (stationPulseMidpoint A B hA hB).2 hGram
  obtain ⟨L, hL, hError, hCayley, hRank⟩ := stationPulseRank_log K hK hNorm
  let X : Matrix (AxisIndex α) (AxisIndex α) ℝ := (1/2:ℝ) • K
  have hX : ‖X‖ < 1 := by
    have hXNorm : ‖X‖ = (1/2:ℝ) * ‖K‖ := by simp [X, norm_smul]
    rw [hXNorm]
    linarith
  have hUnit : IsUnit (1 - X) := (Units.oneSub X hX).isUnit
  have hSum : X * A + X * B = B - A := by
    rw [← Matrix.mul_add]
    change ((1/2:ℝ) • K) * (A+B) = B-A
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
    exact hKR
  have hSame : (1 + X) * A = (1 - X) * B := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul]
    calc
      _ = A + (X * A + X * B) - X * B := by abel
      _ = _ := by rw [hSum]; abel
  have hEq : (1 - X) * (NormedSpace.exp L * A) = (1 - X) * B := by
    rw [← Matrix.mul_assoc, show (1 - X) * NormedSpace.exp L = 1 + X from hCayley]
    exact hSame
  refine ⟨L, hL, hError, hRank, ?_⟩
  have hCancel := congrArg (Ring.inverse (1 - X) * ·) hEq
  simpa only [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hUnit, Matrix.one_mul] using hCancel

theorem stationPulseCayley (A B : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1) :
    let R := (1/2:ℝ) • (A+B)
    let K := stationPulseMidGenerator R (B-A)
    IsUnit (symplecticAdjoint R * R) → ‖K‖ ≤ 1/2 →
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ ‖L - K‖ ≤ ‖K‖^3 ∧ NormedSpace.exp L * A = B := by
  intro R K hg hk
  obtain ⟨L,hL,hlog,_,hmove⟩ := stationPulseCayley_rank A B hA hB hg hk
  exact ⟨L,hL,hlog,hmove⟩

end QG.Scalar.Measurements.Stations
