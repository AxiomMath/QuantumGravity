import QG.Scalar.Laboratory.Newton.Densities.NewtonGramJets

/-! Strong phase differentiability and scalar differentiation under the center integral. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private diagonal diagonal_fderiv_integrable diagonal_hessian diagonalExcept
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev GramPhase := ↥freeSpace
private abbrev GramDual := GramPhase →L[ℝ] ℝ

private local instance : NormedAddCommGroup GramDual := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ GramDual := ContinuousLinearMap.toNormedSpace

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

private theorem gramIntegral_eq :
    (fun x => ∫ b, diagonal (newtonCenterGramCoefficient L hw hwC b) x) =
      newtonCenterGram L hw hwC := by
  funext x
  exact integral_congr_ae (Eventually.of_forall fun b =>
    newtonCenterGramCoefficient_diagonal L hw hwC x b)

private theorem gramDiagonal_fderiv (b : Space3) :
    fderiv ℝ (diagonal (newtonCenterGramCoefficient L hw hwC b)) =
      fun x => newtonCenterGramDeriv L hw hwC x b := by
  rw [show diagonal (newtonCenterGramCoefficient L hw hwC b) =
    (fun x => newtonCenterGramIntegrand L hw hwC x b) from
      funext fun x => newtonCenterGramCoefficient_diagonal L hw hwC x b]
  exact funext fun x => (newtonCenterGramIntegrand_hasFDerivAt L hw hwC x b).fderiv

private theorem gramDiagonal_hessian (x : GramPhase) (b : Space3) :
    fderiv ℝ (fderiv ℝ (diagonal (newtonCenterGramCoefficient L hw hwC b))) x =
      newtonCenterGramHessian L hw hwC x b := by
  rw [gramDiagonal_fderiv L hw hwC b]
  exact (newtonCenterGramDeriv_hasFDerivAt L hw hwC x b).fderiv

variable (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Set.Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Set.Icc 0 1)

include hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁

/-- The integrated degree-six coefficient makes the weighted center Gram analytic at every phase. -/
theorem newtonCenterGram_analyticAt (x : GramPhase) :
    AnalyticAt ℝ (newtonCenterGram L hw hwC) x := by
  obtain ⟨C, hC⟩ := newtonCenterGramCoefficient_bounds L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  let G := trialCenterIntegrateMultilinear (newtonCenterGramCoefficient L hw hwC)
    (fun u => (hC u).1) C (fun u => (hC u).2)
  have hG : diagonal G = newtonCenterGram L hw hwC := by
    rw [← gramIntegral_eq L hw hwC]
    rfl
  rw [← hG]
  exact G.analyticAt.comp
    ((ContinuousLinearMap.pi (fun _ : Fin 6 => ContinuousLinearMap.id ℝ GramPhase)).analyticAt x)

theorem newtonCenterGram_differentiable :
    Differentiable ℝ (newtonCenterGram L hw hwC) :=
  fun x => (newtonCenterGram_analyticAt L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x).differentiableAt

theorem newtonCenterGram_fderiv_differentiable :
    Differentiable ℝ (fderiv ℝ (newtonCenterGram L hw hwC)) :=
  fun x => (newtonCenterGram_analyticAt L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x).fderiv.differentiableAt

/-- In each pair of directions the scalar derivative and Hessian integrands are integrable. -/
theorem newtonCenterGram_jets_integrable (x u v : GramPhase) :
    Integrable (fun b => newtonCenterGramDeriv L hw hwC x b u) ∧
      Integrable (fun b => newtonCenterGramHessian L hw hwC x b u v) := by
  classical
  obtain ⟨_, hC⟩ := newtonCenterGramCoefficient_bounds L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  refine ⟨?_, ?_⟩
  · simpa only [gramDiagonal_fderiv L hw hwC] using
      diagonal_fderiv_integrable (newtonCenterGramCoefficient L hw hwC) (fun t => (hC t).1) x u
  · have h : Integrable (fun b =>
        fderiv ℝ (fderiv ℝ (diagonal (newtonCenterGramCoefficient L hw hwC b))) x u v) := by
      simp only [diagonal_hessian, ContinuousMultilinearMap.linearDeriv_apply]
      exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        (hC (Function.update (Function.update (fun _ => x) i v) j (diagonalExcept i u j))).1))
    simpa only [gramDiagonal_hessian L hw hwC] using h

/-- The first and second strong phase derivatives are the scalar integrals of the
pointwise jets, whose wave and localized density terms are given by
`newtonCenterGramDeriv_apply` and `newtonCenterGramHessian_apply`. -/
theorem newtonCenterGram_fderiv_integrals (x u v : GramPhase) :
    (fderiv ℝ (newtonCenterGram L hw hwC) x u =
      ∫ b, newtonCenterGramDeriv L hw hwC x b u) ∧
    (fderiv ℝ (fderiv ℝ (newtonCenterGram L hw hwC)) x u v =
      ∫ b, newtonCenterGramHessian L hw hwC x b u v) := by
  obtain ⟨C, hC⟩ := newtonCenterGramCoefficient_bounds L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have h := trialCenterIntegrateFiniteCoefficients (fun _ : Unit => 6)
    (fun _ => newtonCenterGramCoefficient L hw hwC)
    (fun _ t => (hC t).1) (fun _ => C) (fun _ t => (hC t).2) x u v
  dsimp only at h
  simpa only [Fintype.sum_unique, gramIntegral_eq L hw hwC, gramDiagonal_fderiv L hw hwC,
    (newtonCenterGramDeriv_hasFDerivAt L hw hwC x _).fderiv] using h

end QG.Scalar.Laboratory
