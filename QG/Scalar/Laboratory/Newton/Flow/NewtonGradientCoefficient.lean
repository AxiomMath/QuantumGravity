import QG.Scalar.Laboratory.Newton.Flow.NewtonPolynomialGradient

/-! Algebraic multilinear coefficients obtained from scalar polynomial derivatives. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F]

/-- Apply an algebraic linear map to the dual-valued derivative
coefficient. The resulting coefficient is algebraically multilinear. -/
def newtonGradientCoefficient {n : ℕ} (A : (E →L[ℝ] ℝ) →ₗ[ℝ] F)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) :
    MultilinearMap ℝ (fun _ : Fin n => E) F :=
  A.compMultilinearMap (newtonPolynomialGradient B).toMultilinearMap

theorem newtonGradientCoefficient_diagonal {n : ℕ} (A : (E →L[ℝ] ℝ) →ₗ[ℝ] F)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) (x : E) :
    A (fderiv ℝ (fun z : E => B (fun _ => z)) x) = newtonGradientCoefficient A B (fun _ => x) := by
  rw [← newtonPolynomialGradient_diagonal B x]
  rfl

/-- The lifted derivative of a finite sum is the same sum of the
algebraic derivative diagonals, allowing the degrees to vary. -/
theorem newtonGradientCoefficient_sum {J : Type*} (s : Finset J) (n : J → ℕ)
    (A : (E →L[ℝ] ℝ) →ₗ[ℝ] F)
    (B : ∀ j : J, ContinuousMultilinearMap ℝ (fun _ : Fin (n j + 1) => E) ℝ) (x : E) :
    A (fderiv ℝ (fun z : E => ∑ j ∈ s, B j (fun _ => z)) x) =
      ∑ j ∈ s, newtonGradientCoefficient A (B j) (fun _ => x) := by
  have hDiff (j : J) : DifferentiableAt ℝ (fun z : E => B j (fun _ => z)) x := by
    let D : E →L[ℝ] (Fin (n j + 1) → E) :=
      ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
    exact (((B j).hasFDerivAt (D x)).comp x D.hasFDerivAt).differentiableAt
  rw [fderiv_fun_sum (fun j _ => hDiff j), map_sum]
  exact Finset.sum_congr rfl fun j _ => newtonGradientCoefficient_diagonal A (B j) x

end QG.Scalar.Laboratory
