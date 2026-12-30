import QG.Scalar.Laboratory.Newton.Densities.NewtonDiagonalBound
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientCoefficient
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements

/-! Convert uniform bounds on partial masses to geometric operator
bounds on each increment of a physical derivative. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A diagonal bound suffices. In particular an unbounded algebraic
inverse to the weak pairing can be applied before using this result. -/
theorem newton_increment_bound {d : ℕ} {f : ℕ → E → F}
    (h : ∀ n, ∃ p : MultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
      newtonIncrement f n = fun x => p (fun _ => x))
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hB : ∀ N x, ‖x‖ ≤ r → ‖f N x‖ ≤ C)
    (n : ℕ) :
    ∃ q : ContinuousMultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
      newtonIncrement f n = (fun x => q (fun _ => x)) ∧ ‖q‖ ≤ 2*C * (6/r)^(n+d) := by
  obtain ⟨p,hp⟩ := h n
  have bound (x : E) (hx : ‖x‖ ≤ r) : ‖p (fun _ => x)‖ ≤ 2*C := by
    rw [← congrFun hp x, two_mul]
    cases n with
    | zero => exact (hB 0 x hx).trans (le_add_of_nonneg_right hC)
    | succ n => exact (norm_sub_le _ _).trans (add_le_add (hB (n+1) x hx) (hB n x hx))
  obtain ⟨q,hq,hBq⟩ := newton_diagonal_bound p hr (by positivity : 0 ≤ 2*C) bound
  exact ⟨q,hp.trans (funext fun x => (hq x).symm),hBq⟩

/-- Differentiation and any algebraic lifting of the scalar derivative
preserve the increments with one fewer slot. -/
theorem NewtonIncrements.lift {d : ℕ} {f : ℕ → E → ℝ} (h : NewtonIncrements (d+1) f)
    (A : (E →L[ℝ] ℝ) →ₗ[ℝ] F) (n : ℕ) :
    ∃ p : MultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
      newtonIncrement (fun k x => A (fderiv ℝ (f k) x)) n = fun x => p (fun _ => x) := by
  have hn := h n
  rw [← Nat.add_assoc] at hn
  obtain ⟨B,hB⟩ := hn
  refine ⟨newtonGradientCoefficient A B, funext fun x => ?_⟩
  rw [← newtonGradientCoefficient_diagonal, ← hB]
  cases n with
  | zero => rfl
  | succ n =>
    rw [newtonIncrement, newtonIncrement, Pi.sub_apply, fderiv_sub
      (h.analyticAt _ x).differentiableAt (h.analyticAt _ x).differentiableAt, map_sub]

end QG.Scalar.Laboratory
