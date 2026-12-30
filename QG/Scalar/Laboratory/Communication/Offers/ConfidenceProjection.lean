import QG.Canonical.Confidence
import QG.Witness.Global
import QG.Recognition.TraceDistance

/-! Selective and nonselective projection costs on the original
untested columns. The Hilbert space can already include the flags and idle. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Canonical.Timing Recognition
open scoped InnerProductSpace

private theorem projection_column_cost {H : Hilbert} (P : Op H)
    (hP : ConfidenceProjection P) (B : Op H) (hB : ‖B‖ ≤ 1) (v : H.E) :
    let Q := 1 - P
    ‖⟪P v, B (P v)⟫_ℂ - ⟪v, B v⟫_ℂ‖ ≤ 2 * (‖v‖ * ‖Q v‖) ∧
      ‖(⟪P v, B (P v)⟫_ℂ + ⟪Q v, B (Q v)⟫_ℂ) - ⟪v, B v⟫_ℂ‖ ≤ 2 * (‖v‖ * ‖Q v‖) := by
  let Q := 1 - P
  have hSplit : P v + Q v = v := by simp [Q, sub_apply, one_apply_eq_self]
  have hPnorm : ‖P v‖ ≤ ‖v‖ := by
    have h := confidenceProjection_split P hP v
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖Q v‖])
  have hBnorm (u : H.E) : ‖B u‖ ≤ ‖u‖ :=
    (B.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
  have hDiff : ‖P v - v‖ = ‖Q v‖ := by
    change ‖P v - v‖ = ‖(1 - P) v‖
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (‖P v‖ + ‖v‖) * ‖P v - v‖ := diagonalGap hB _ _
      _ ≤ _ := by rw [hDiff]; nlinarith [mul_le_mul_of_nonneg_right hPnorm (norm_nonneg (Q v))]
  · have hEq : (⟪P v, B (P v)⟫_ℂ + ⟪Q v, B (Q v)⟫_ℂ) - ⟪v, B v⟫_ℂ =
        -(⟪P v, B (Q v)⟫_ℂ + ⟪Q v, B (P v)⟫_ℂ) := by
      conv_lhs => arg 2; rw [← hSplit, map_add, inner_add_left, inner_add_right, inner_add_right]
      abel
    rw [hEq, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have hpq := (norm_inner_le_norm (𝕜 := ℂ) (P v) (B (Q v))).trans
      (mul_le_mul_of_nonneg_left (hBnorm _) (norm_nonneg _))
    have hqp := (norm_inner_le_norm (𝕜 := ℂ) (Q v) (B (P v))).trans
      (mul_le_mul_of_nonneg_left (hBnorm _) (norm_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right hPnorm (norm_nonneg (Q v))]

/-- The trace observations of either the successful branch or the sum
over both branches differ from the untested observation by at most twice
the square root of the failure probability in the same original state. -/
theorem confidence_projection_read_error {H : Hilbert} (P : Op H)
    (hP : ConfidenceProjection P) (ρ : State H) (B : Op H) (hB : ‖B‖ ≤ 1) :
    let Q := 1 - P
    let b := 2 * Real.sqrt (probability ρ Q)
    ‖ρ.read (sandwich P B) - ρ.read B‖ ≤ b ∧
      ‖ρ.read (sandwich P B + sandwich Q B) - ρ.read B‖ ≤ b := by
  let Q := 1 - P
  have hQsymm : Q.adjoint = Q := by
    simp only [Q, map_sub, hP.1.adjoint_eq]
    congr 1
    exact ContinuousLinearMap.adjoint_one
  have hQid : Q * Q = Q := by
    have hi := hP.2.eq
    change (1 - P) * (1 - P) = 1 - P
    rw [mul_sub, mul_one, sub_mul, one_mul, hi, sub_self, sub_zero]
  have hQpos : ∀ u : H.E, ‖Q u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u
    linarith [confidenceProjection_split P hP u, sq_nonneg ‖P u‖]
  have hSum := Summable.of_nonneg_of_le (fun j => sq_nonneg ‖Q (ρ.vec j)‖)
    (fun j => hQpos (ρ.vec j)) ρ.trace_one.summable
  have hFailure : probability ρ Q = ∑' j, ‖Q (ρ.vec j)‖ ^ 2 := by
    have hQeq : sandwich Q (1 : Op H) = Q := by
      change Q.adjoint * (1 * Q) = Q
      rw [hQsymm, one_mul, hQid]
    calc
      _ = (ρ.read (sandwich Q (1 : Op H))).re := by rw [hQeq]; rfl
      _ = (∑' j, (↑(‖Q (ρ.vec j)‖ ^ 2) : ℂ)).re := by
        rw [← (sandwichSum ρ Q (1 : Op H)).tsum_eq]
        congr 1
        apply tsum_congr
        intro j
        rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      _ = _ := by rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hPfail : 0 ≤ probability ρ Q := by rw [hFailure]; positivity
  have hReadSum :
      HasSum (fun j => ‖Q (ρ.vec j)‖ ^ (2 : ℝ)) (Real.sqrt (probability ρ Q) ^ (2 : ℝ)) := by
    rw [Real.rpow_two, Real.sq_sqrt hPfail, hFailure]
    simpa only [Real.rpow_two] using hSum.hasSum
  obtain ⟨C, _, hC, hCT⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    Real.HolderConjugate.two_two zero_le_one (Real.sqrt_nonneg (probability ρ Q))
    (fun j => norm_nonneg (ρ.vec j)) (fun j => norm_nonneg (Q (ρ.vec j)))
    (by simpa only [Real.rpow_two, one_pow] using ρ.trace_one) hReadSum
  have hCosts := fun j => projection_column_cost P hP B hB (ρ.vec j)
  refine ⟨?_, ?_⟩
  · exact (((sandwichSum ρ P B).sub (readSum ρ B)).norm_le_of_bounded
      (hCT.mul_left 2) fun j => (hCosts j).1).trans (by linarith)
  · rw [readAdd]
    exact ((((sandwichSum ρ P B).add (sandwichSum ρ Q B)).sub (readSum ρ B)).norm_le_of_bounded
      (hCT.mul_left 2) fun j => (hCosts j).2).trans (by linarith)

end QG.Scalar.Measurements.Laboratory
