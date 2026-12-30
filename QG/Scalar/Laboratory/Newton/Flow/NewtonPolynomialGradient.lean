import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! A multilinear coefficient for the derivative of a scalar diagonal. -/

noncomputable section

namespace QG.Scalar.Laboratory

open private diagonal diagonal_deriv from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Each of the original slots of the scalar coefficient contributes
once as the derivative direction. The other slots form the multilinear
coefficient with values in the continuous dual. -/
def newtonPolynomialGradient {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] ℝ) :=
  ∑ i : Fin (n + 1), (B.curryMid i).flipMultilinear

/-- Evaluating the dual-valued coefficient on the diagonal gives the
Fréchet derivative of the original scalar diagonal. -/
theorem newtonPolynomialGradient_diagonal {n : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) (x : E) :
    newtonPolynomialGradient B (fun _ => x) = fderiv ℝ (fun z : E => B (fun _ => z)) x := by
  apply ContinuousLinearMap.ext
  intro v
  change newtonPolynomialGradient B (fun _ => x) v = fderiv ℝ (diagonal B) x v
  have hSlot (i : Fin (n + 1)) :
      i.insertNth v (fun _ => x) = Function.update (fun _ => x) i v :=
    Fin.insertNth_removeNth i v (fun _ => x)
  rw [diagonal_deriv, ContinuousMultilinearMap.linearDeriv_apply]
  simp only [newtonPolynomialGradient, sum_apply, ContinuousLinearMap.flipMultilinear_apply_apply,
    ContinuousMultilinearMap.curryMid_apply, hSlot]

end QG.Scalar.Laboratory
