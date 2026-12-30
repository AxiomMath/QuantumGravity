import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIntegral

/-! The physical derivative of the integrated removal Gram. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

private abbrev GramPhase := ↥freeSpace
private local instance : CompleteSpace GramPhase := freeSpace_closed.completeSpace_coe

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
  {L : TrialEinsteinCenterOperators η θ θ' A R}
  {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
  (P : TrialEinsteinCenterPullback L) (x : GramPhase)

private def gramLocalGradient (b : Space3) : GramPhase :=
  ‖L.wave b x‖ ^ 2 • P.localizeAdjoint b (newtonGramDensityGradient hw hwC (L.localize b x))

/-- The physical gradient combines the original position-wave pullback
with the integral of the wave intensity times the localized adjoint. -/
def newtonCenterGramGradient : GramPhase :=
  P.wavePullback (fun b => newtonGramDensity hw hwC (L.localize b x)) x +
    ∫ b, gramLocalGradient hw hwC P x b

/-- Testing the physical gradient against any strong direction gives the
derivative of the literal integrated center Gram. -/
theorem newtonCenterGramGradient_hasFDerivAt
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (hMultiplier : ∃ B, trialEinsteinMultiplierBound
      (fun b => newtonGramDensity hw hwC (L.localize b x)) B)
    (hLocal : Integrable (gramLocalGradient hw hwC P x)) :
    HasFDerivAt (newtonCenterGram L hw hwC) (trialWeakPhasePair (newtonCenterGramGradient hw hwC P x)) x := by
  have hEq : trialWeakPhasePair (newtonCenterGramGradient hw hwC P x) =
      fderiv ℝ (newtonCenterGram L hw hwC) x := by
    apply ContinuousLinearMap.ext
    intro v
    let test := trialWeakPhasePair.flip v
    let localTerm (b : Space3) := ‖L.wave b x‖ ^ 2 *
      trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b x)) (L.localize b v)
    let wave (b : Space3) := newtonGramDensity hw hwC (L.localize b x) * centerPair (L.wave b) x v
    have hId (b : Space3) : test (gramLocalGradient hw hwC P x b) = localTerm b := by
      simp only [test, gramLocalGradient, ContinuousLinearMap.flip_apply, map_smul,
        smul_eq_mul, P.localize_identity, localTerm]
    have hLocalScalar : Integrable localTerm := by
      simpa only [Function.comp_apply, hId] using test.integrable_comp hLocal
    have hSplit (b : Space3) : newtonCenterGramDeriv L hw hwC x b v = localTerm b + wave b := by
      change _ = localTerm b + newtonGramDensity hw hwC (L.localize b x) * centerPair (L.wave b) x v
      rw [newtonCenterGramDeriv_apply, centerPair_apply]
    have hWave : Integrable wave := by
      have hJet := (newtonCenterGram_jets_integrable L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x v v).1
      refine (hJet.sub hLocalScalar).congr (Eventually.of_forall fun b => ?_)
      change newtonCenterGramDeriv L hw hwC x b v - localTerm b = wave b
      rw [hSplit, add_sub_cancel_left]
    rw [newtonCenterGramGradient, map_add, add_apply, P.wave_identity _ _ _ hMultiplier,
      (newtonCenterGram_fderiv_integrals L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x v v).1]
    change (∫ b, wave b) + test (∫ b, gramLocalGradient hw hwC P x b) = _
    rw [← test.integral_comp_comm hLocal]
    simp only [hId, hSplit]
    rw [integral_add hLocalScalar hWave]
    exact add_comm _ _
  rw [hEq]
  exact (newtonCenterGram_differentiable L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x).hasFDerivAt

end QG.Scalar.Laboratory
