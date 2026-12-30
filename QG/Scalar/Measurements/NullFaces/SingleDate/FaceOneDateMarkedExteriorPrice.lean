import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
/-! The three marked legs cost only a polynomial in the filling degree. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Laboratory

open QG.Canonical.ReserveFibre (symmetrization)
open private symmetrization_sq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

theorem oneDateMarked_factor_le (n : ℕ) :
    symmetrization n 0 3 ≤ ((n : ℝ) + 3) ^ 2 := by
  have hS : 0 ≤ symmetrization n 0 3 := Real.sqrt_nonneg _
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hFac : ((n + (0 + 3)).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    norm_cast
    simp only [Nat.zero_add, Nat.factorial_succ, mul_assoc]
  apply (sq_le_sq₀ hS (sq_nonneg _)).mp
  rw [symmetrization_sq, hFac, Nat.factorial_zero, mul_one]
  norm_num [Nat.factorial] at *
  have hCancel : (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ↑n.factorial) /
       (↑n.factorial * 6) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) / 6 := by
    field_simp [hF.ne']
  rw [hCancel]
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hX : 0 ≤ (n : ℝ) + 3 := by positivity
  have h₁ : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 3) * ((n : ℝ) + 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hX
  have h₂ : ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 3) ^ 3 := by
    calc
      _ ≤ (((n : ℝ) + 3) * ((n : ℝ) + 3)) * ((n : ℝ) + 3) :=
        mul_le_mul h₁ (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have h₃ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (n : ℝ) + 3 by linarith)
    (pow_nonneg hX 3)
  nlinarith only [h₂, h₃, pow_nonneg hX 3]

theorem oneDateMarked_factor_scale {n : ℕ} {K Q : ℝ} (hK : 1 ≤ K)
    (hn : (n : ℝ) ≤ Q * K ^ 3) :
    symmetrization n 0 3 ≤ (Q + 3) ^ 2 * K ^ 6 := by
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hDegree : (n : ℝ) + 3 ≤ (Q + 3) * K ^ 3 := by
    calc
      _ ≤ Q * K ^ 3 + 3 * K ^ 3 :=
        add_le_add hn (by linarith)
      _ = _ := by ring
  calc
    _ ≤ ((n : ℝ) + 3) ^ 2 := oneDateMarked_factor_le n
    _ ≤ ((Q + 3) * K ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hDegree 2
    _ = _ := by ring

end QG.Scalar.Laboratory
