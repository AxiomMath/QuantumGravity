import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Strong derivatives of a single homogeneous diagonal. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def diagonal (n : ℕ) : E →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E

private theorem norm_diagonal_apply_le (n : ℕ) (x : E) :
    ‖diagonal n x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => le_rfl

private theorem norm_diagonal_le (n : ℕ) : ‖(diagonal n : E →L[ℝ] (Fin n → E))‖ ≤ 1 := by
  refine (diagonal n : E →L[ℝ] (Fin n → E)).opNorm_le_bound zero_le_one fun x => ?_
  simpa only [one_mul] using norm_diagonal_apply_le n x

/-- A continuous multilinear coefficient evaluated on the diagonal is smooth
to every fixed order. -/
theorem newton_diagonal_contDiff {n : ℕ} (p : E [×n]→L[ℝ] F) (k : ℕ) :
    ContDiff ℝ k (fun x : E => p (fun _ => x)) :=
  p.contDiff.comp_continuousLinearMap (g := diagonal n)

/-- The operator norm of a diagonal derivative has the descending-factorial
bound, including the degree-zero and derivative-order-zero cases. -/
theorem newton_diagonal_jet_bound {n : ℕ} (p : E [×n]→L[ℝ] F) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y : E => p (fun _ => y)) x‖ ≤
      (n.descFactorial k : ℝ) * ‖p‖ * ‖x‖^(n-k) := by
  change ‖iteratedFDeriv ℝ k ((p : (Fin n → E) → F) ∘ diagonal n) x‖ ≤ _
  rw [(diagonal n).iteratedFDeriv_comp_right (p.contDiff : ContDiff ℝ k p) x le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k p (diagonal n x)‖ *
          ∏ _i : Fin k, ‖(diagonal n : E →L[ℝ] (Fin n → E))‖ :=
      (iteratedFDeriv ℝ k p (diagonal n x)).norm_compContinuousLinearMap_le _
    _ ≤ ‖iteratedFDeriv ℝ k p (diagonal n x)‖ := by
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_diagonal_le n
    _ ≤ (n.descFactorial k : ℝ) * ‖p‖ * ‖diagonal n x‖^(n-k) := by
      simpa only [Fintype.card_fin] using p.norm_iteratedFDeriv_le k (diagonal n x)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_diagonal_apply_le n x) _)
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

end QG.Scalar.Laboratory
