import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionScale
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramPosition

/-! Inverse-width position estimates for the installed Newton densities. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

private abbrev E := ↥freeSpace

private abbrev PhaseJet := Space3 →L[ℝ] E
private abbrev PhaseHessian := Space3 →L[ℝ] PhaseJet
private abbrev First := Space3 →L[ℝ] ℝ
private local instance : NormedAddCommGroup PhaseJet := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseJet := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup PhaseHessian := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseHessian := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace

set_option linter.unusedVariables false in
/-- The installed Einstein Taylor density retains the inverse width in its
first derivative and its square in the second derivative. -/
theorem newton_scaled_density (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) (t β : ℝ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
      (q : Space3 → E) (q₁ : Space3 → Space3 →L[ℝ] E)
      (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E),
      0 ≤ β → β ≤ t → t ≤ r →
      (∀ b, HasFDerivAt q (q₁ b) b) → (∀ b, HasFDerivAt q₁ (q₂ b) b) →
      (∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t * ℓ⁻¹ ∧ ‖q₂ b‖ ≤ t * (ℓ⁻¹)^2) →
      let f := fun b => trialEinsteinDensity c N β (q b)
      let B := C * t ^ 5
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
        |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2 := by
  obtain ⟨r, C, hr, hC, hDensity⟩ := trialEinsteinDensity_positionBounds c
  refine ⟨r, C, hr, hC, ?_⟩
  intro N t β ℓ hℓ q q₁ q₂ hβ hβt htr
  exact newton_position_scale hℓ (trialEinsteinDensity c N β)
    (fun Q Q₁ Q₂ => hDensity N t β Q Q₁ Q₂ hβ hβt htr) q q₁ q₂

set_option linter.unusedVariables false in
/-- The weighted removal Gram density has the same inverse-width derivative
factors with its quartic price. -/
theorem newton_scaled_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
      {t ℓ : ℝ} (hℓ : 1 ≤ ℓ)
      (q : Space3 → E) (q₁ : Space3 → Space3 →L[ℝ] E)
      (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E),
      (∀ b, HasFDerivAt q (q₁ b) b) → (∀ b, HasFDerivAt q₁ (q₂ b) b) →
      (∀ b, ‖q b‖ ≤ t ∧ ‖q₁ b‖ ≤ t * ℓ⁻¹ ∧ ‖q₂ b‖ ≤ t * (ℓ⁻¹)^2) →
      let f := fun b => newtonGramDensity hw hwC (q b)
      let B := C * M * t ^ 4
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
        |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2 := by
  obtain ⟨C, hC, hGram⟩ := newtonGramDensity_positionBounds
  refine ⟨C, hC, ?_⟩
  intro w M hw hwC t ℓ hℓ q q₁ q₂
  exact newton_position_scale hℓ (newtonGramDensity hw hwC) (hGram hw hwC) q q₁ q₂

end QG.Scalar.Laboratory
