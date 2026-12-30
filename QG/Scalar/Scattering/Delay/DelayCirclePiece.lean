import QG.Scalar.Scattering.Delay.DelayPieceProjection
import QG.Scalar.Scattering.Delay.DelayCircleEvolution

/-! The two faces of the exact circle operation lie on one logarithmic piece. -/

noncomputable section

open NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op H)

variable {c : Constants} {x : Realized c}

private theorem delayCircleGenerator_support (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) :
    let P := Pna x d n a
    let X := delayCircleGenerator p A d ϑ n a
    P * X = X ∧ X * P = X := by
  let P := Pna x d n a
  let B₀ := B x d.g n (d.D n)
  let K := delayPieceQuartic p A d n a
  let T := (delayPieceCarrier x d ϑ).op
  let W := P * (T * K + K * T) * P
  have hP : P * P = P := ContinuousLinearMap.ext (delayPna_idempotent x d n a)
  have hL₁ : P * (P * B₀ * P) = P * B₀ * P := by
    rw [← mul_assoc, ← mul_assoc, hP]
  have hL₂ : P * B₀ * P * P = P * B₀ * P := by rw [mul_assoc (P * B₀), hP]
  have hW₁ : P * W = W := by
    dsimp only [W]
    rw [← mul_assoc, ← mul_assoc, hP]
  have hW₂ : W * P = W := by
    dsimp only [W]
    rw [mul_assoc (P * _), hP]
  let U := 1 - P * B₀ * P
  have h₁ : P * U * W = U * W := by
    simp only [U, mul_sub, mul_one, sub_mul, one_mul, hL₁, hW₁]
  have h₂ : W * (U * P) = W * U := by
    simp only [U, sub_mul, one_mul, mul_sub, hL₂, hW₂, mul_one]
  have he : delayCircleGenerator p A d ϑ n a = U * ((-1 / 4 : ℂ) • W) * U := rfl
  dsimp only
  change P * delayCircleGenerator p A d ϑ n a = delayCircleGenerator p A d ϑ n a ∧
    delayCircleGenerator p A d ϑ n a * P = delayCircleGenerator p A d ϑ n a
  rw [he]
  constructor
  · rw [← mul_assoc, ← mul_assoc]
    simp only [mul_smul_comm, h₁]
  · rw [mul_assoc (U * _), mul_assoc U]
    simp only [smul_mul_assoc, h₂, mul_assoc]

/-- The bounded unitary circle evolution preserves the selected piece and
is the identity on its orthogonal complement. -/
theorem delayCircleEvolution_piece (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (s : ℝ) :
    let P := Pna x d n a
    let U := exp (s • delayCircleGenerator p A d ϑ n a)
    P * U = U * P ∧ (1 - P) * U = 1 - P := by
  let P := Pna x d n a
  let X := delayCircleGenerator p A d ϑ n a
  let Y := s • X
  have hX := delayCircleGenerator_support p A d ϑ n a
  have hYP : Y * P = Y := by
    dsimp only [Y]
    rw [smul_mul_assoc, hX.2]
  have hPY : P * Y = Y := by
    dsimp only [Y]
    rw [mul_smul_comm, hX.1]
  have hcomm : Commute P Y := hPY.trans hYP.symm
  have hzero : SemiconjBy (1-P) Y 0 := by
    rw [SemiconjBy, sub_mul, one_mul, hPY, sub_self, zero_mul]
  refine ⟨hcomm.exp_right.eq, ?_⟩
  simpa only [exp_zero, one_mul] using hzero.exp_right.eq

end QG.Scalar.Scattering
