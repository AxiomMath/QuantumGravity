import QG.Scalar.Scattering.LateTime.Groups.LateSoftCone
import QG.Scalar.Scattering.PhaseSpace.ActiveBandPartition

/-! First-derivative price of the canonical angular partition. -/

noncomputable section

namespace QG.Scalar.Scattering
open QG.Canonical.ActiveBands
open private lateSoft_step_fderiv_bound from QG.Scalar.Scattering.LateTime.Groups.LateSoftCone

private theorem late_angular_rescale {A : ℝ} (hA : ∀ x, ‖deriv step x‖ ≤ A) (k : ℕ) (x : ℝ) :
    ‖deriv (fun y => step (y / dyad k)) x‖ ≤ A * 4^k := by
  have hs := ((step_smooth 1).differentiable (by norm_num) (x/dyad k)).hasDerivAt
  have hInner : HasDerivAt (fun y : ℝ => y/dyad k) (1/dyad k) x :=
    (hasDerivAt_id x).div_const (dyad k)
  have h := hs.comp x hInner
  have he : 1 / dyad k = (4 : ℝ)^k := by rw [one_div, dyad, inv_pow, inv_inv]
  change ‖deriv (step ∘ fun y => y / dyad k) x‖ ≤ _
  rw [h.deriv, he, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (4 : ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (hA _) (by positivity)

/-- The canonical angular partition loses at most one reciprocal angular width. -/
theorem late_angular_jet : ∃ C ≥ (0 : ℝ), ∀ (k : ℕ) (x : ℝ),
    ‖deriv (canonicalActiveBands.angular k) x‖ ≤ C*4^k := by
  obtain ⟨A, hA, h⟩ := lateSoft_step_fderiv_bound
  have h' (x : ℝ) : ‖deriv step x‖ ≤ A := by rw [norm_deriv_eq_norm_fderiv]; exact h x
  refine ⟨2*A, by positivity, fun k x => ?_⟩
  cases k with
  | zero =>
    change ‖deriv step x‖ ≤ _
    rw [pow_zero, mul_one]
    exact (h' x).trans (by linarith)
  | succ k =>
    change ‖deriv (fun y => step (y / dyad (k+1)) - step (y / dyad k)) x‖ ≤ _
    have hd (n : ℕ) : DifferentiableAt ℝ (fun y => step (y / dyad n)) x := by
      change DifferentiableAt ℝ (step ∘ fun y => y / dyad n) x
      exact ((step_smooth 1).differentiable (by norm_num) (x/dyad n)).comp x
        ((hasDerivAt_id x).div_const (dyad n)).differentiableAt
    rw [deriv_fun_sub (hd _) (hd _)]
    have hm : A*4^k ≤ A*4^(k+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) hA
    exact (norm_sub_le _ _).trans
      ((add_le_add (late_angular_rescale h' (k+1) x) ((late_angular_rescale h' k x).trans hm)).trans_eq
        (by ring))

end QG.Scalar.Scattering
