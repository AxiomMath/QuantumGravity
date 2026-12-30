import QG.Scalar.Scattering.Collision.Generators.FullOrderedCore

/-! Replacement of stepwise contractions in a paired ordered product. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The first `i` operations, applied to the input in chronological order. -/
def latePrefix (X : ℕ → Op x.H) (i : ℕ) (u : x.H.E) : x.H.E :=
  orderedEndProduct id (fun j : Fin i => X j.val) u

private theorem lateReplace_prefix_succ (X : ℕ → Op x.H) (i : ℕ) (u : x.H.E) :
    latePrefix X (i + 1) u = X i (latePrefix X i u) := rfl

private theorem lateReplace_prefix_contract (X : ℕ → Op x.H) (i : ℕ) (u : x.H.E)
    (hX : ∀ n < i, ‖X n‖ ≤ 1) : ‖latePrefix X i u‖ ≤ ‖u‖ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [lateReplace_prefix_succ]
    refine ((X i).le_opNorm _).trans (?_ : ‖X i‖ * ‖latePrefix X i u‖ ≤ ‖u‖)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hX i (Nat.lt_succ_self _))).trans
      (ih (fun n hn => hX n (hn.trans (Nat.lt_succ_self _))))

private theorem lateReplace_prefix_error (X Y : ℕ → Op x.H) (i : ℕ) (u : x.H.E) {E : ℝ}
    (hX : ∀ n < i, ‖X n‖ ≤ 1)
    (hdefect : ∀ n < i, ‖X n (latePrefix Y n u) - Y n (latePrefix Y n u)‖ ≤ E) :
    ‖latePrefix X i u - latePrefix Y i u‖ ≤ (i : ℝ) * E := by
  induction i with
  | zero =>
    change ‖u - u‖ ≤ ((0 : ℕ) : ℝ) * E
    simp
  | succ i ih =>
    have hi := Nat.lt_succ_self i
    have hprev := ih (fun n hn => hX n (hn.trans hi)) (fun n hn => hdefect n (hn.trans hi))
    rw [lateReplace_prefix_succ, lateReplace_prefix_succ]
    calc
      _ ≤ ‖X i (latePrefix X i u) - X i (latePrefix Y i u)‖ +
          ‖X i (latePrefix Y i u) - Y i (latePrefix Y i u)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (i : ℝ) * E + E := by
        apply add_le_add _ (hdefect i hi)
        rw [← map_sub]
        exact ((X i).le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hX i hi)).trans hprev)
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- Each step costs at most one defect on its comparison prefix.
The pairing uses the actual outgoing norm and the comparison incoming norm. -/
theorem late_replace_pair (U V P Q : ℕ → Op x.H) (u v : x.H.E) (i j : ℕ) {E : ℝ}
    (hE : 0 ≤ E) (hU : ∀ n < i, ‖U n‖ ≤ 1) (hV : ∀ n < j, ‖V n‖ ≤ 1)
    (hP : ∀ n < i, ‖P n‖ ≤ 1)
    (hu : ∀ n < i, ‖U n (latePrefix P n u) - P n (latePrefix P n u)‖ ≤ E)
    (hv : ∀ n < j, ‖V n (latePrefix Q n v) - Q n (latePrefix Q n v)‖ ≤ E) :
    ‖⟪latePrefix V j v, latePrefix U i u⟫_ℂ - ⟪latePrefix Q j v, latePrefix P i u⟫_ℂ‖ ≤
      ((i : ℝ) * ‖v‖ + (j : ℝ) * ‖u‖) * E := by
  have hu' := lateReplace_prefix_error U P i u hU hu
  have hv' := lateReplace_prefix_error V Q j v hV hv
  have hVo := lateReplace_prefix_contract V j v hV
  have hPi := lateReplace_prefix_contract P i u hP
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪latePrefix V j v, latePrefix P i u⟫_ℂ _).trans ?_
  rw [← inner_sub_right, ← inner_sub_left]
  exact (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul hVo hu' (norm_nonneg _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul hv' hPi (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg j) hE)))).trans_eq
    (by ring)

end QG.Scalar.Scattering
