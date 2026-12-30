import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements
import QG.Scalar.Laboratory.Newton.Flow.NewtonPolynomialGradient

/-! Scalar Hessian increments of Taylor sequences with homogeneous increments. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private theorem diagonalHessian {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => E) ℝ) (v w : E) :
    ∃ q : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ, ∀ x : E,
      q (fun _ => x) = fderiv ℝ (fderiv ℝ (fun z : E => p (fun _ => z))) x v w := by
  let p₁ := (ContinuousLinearMap.apply ℝ ℝ w).compContinuousMultilinearMap
    (newtonPolynomialGradient p)
  let p₂ := (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
    (newtonPolynomialGradient p₁)
  have hFirst : (fun z : E => p₁ (fun _ => z)) =
      fun z => fderiv ℝ (fun x : E => p (fun _ => x)) z w := by
    funext z
    exact congrArg (fun D : E →L[ℝ] ℝ => D w) (newtonPolynomialGradient_diagonal p z)
  refine ⟨p₂, fun x => ?_⟩
  change newtonPolynomialGradient p₁ (fun _ => x) v = _
  rw [newtonPolynomialGradient_diagonal, hFirst]
  have hA : AnalyticAt ℝ (fun z : E => p (fun _ => z)) x :=
    p.analyticAt.comp
      ((ContinuousLinearMap.pi (fun _ : Fin (n + 2) => ContinuousLinearMap.id ℝ E)).analyticAt x)
  have hEval := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
    hA.fderiv.differentiableAt.hasFDerivAt
  exact congrArg (fun D : E →L[ℝ] ℝ => D v) hEval.fderiv

/-- Testing the Hessian in two fixed directions lowers the degree of
each homogeneous increment by two. -/
theorem NewtonIncrements.hessian {d : ℕ} {f : ℕ → E → ℝ}
    (h : NewtonIncrements (d + 2) f) (v w : E) :
    NewtonIncrements d (fun n x => fderiv ℝ (fderiv ℝ (f n)) x v w) := by
  have hComm (n : ℕ) :
      newtonIncrement (fun k x => fderiv ℝ (fderiv ℝ (f k)) x v w) n =
        fun x => fderiv ℝ (fderiv ℝ (newtonIncrement f n)) x v w := by
    cases n with
    | zero => rfl
    | succ n =>
      have hSub : fderiv ℝ (f (n + 1) - f n) = fderiv ℝ (f (n + 1)) - fderiv ℝ (f n) :=
        funext fun x => fderiv_sub (h.analyticAt (n + 1) x).differentiableAt
          (h.analyticAt n x).differentiableAt
      funext x
      simp only [newtonIncrement, Pi.sub_apply, hSub,
        fderiv_sub (h.analyticAt (n + 1) x).fderiv.differentiableAt
          (h.analyticAt n x).fderiv.differentiableAt, sub_apply]
  intro n
  obtain ⟨p, hp⟩ := h n
  obtain ⟨q, hq⟩ := diagonalHessian (n := n + d) p v w
  refine ⟨q, ?_⟩
  rw [hComm n, hp]
  exact funext fun x => (hq x).symm

end QG.Scalar.Laboratory
