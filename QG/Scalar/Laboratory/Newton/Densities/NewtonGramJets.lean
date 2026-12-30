import QG.Scalar.Laboratory.Newton.Densities.NewtonGramCoefficient

/-! Pointwise phase jets of the literal weighted center integrand. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private centerPair centerPair_apply intensity_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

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

private def gramLocalDeriv (K : GramPhase →L[ℝ] GramPhase) (x : GramPhase) : GramDual :=
  (trialWeakPhasePair (newtonGramDensityGradient hw hwC (K x))).comp K

private def gramLocalHessian (K : GramPhase →L[ℝ] GramPhase) (x : GramPhase) :
    GramPhase →L[ℝ] GramDual :=
  ((ContinuousLinearMap.compL ℝ GramPhase GramPhase ℝ).flip K).comp
    ((trialWeakPhasePair.comp (newtonGramDensityGradientDerivative hw hwC (K x))).comp K)

private theorem gramLocal_hasFDerivAt (K : GramPhase →L[ℝ] GramPhase) (x : GramPhase) :
    HasFDerivAt (newtonGramDensity hw hwC ∘ K) (gramLocalDeriv hw hwC K x) x :=
  (newtonGramDensity_hasFDerivAt hw hwC (K x)).comp x K.hasFDerivAt

private theorem gramLocalDeriv_hasFDerivAt (K : GramPhase →L[ℝ] GramPhase) (x : GramPhase) :
    HasFDerivAt (gramLocalDeriv hw hwC K) (gramLocalHessian hw hwC K x) x := by
  let P := (ContinuousLinearMap.compL ℝ GramPhase GramPhase ℝ).flip K
  have he : gramLocalDeriv hw hwC K =
      (P : GramDual → GramDual) ∘ fderiv ℝ (newtonGramDensity hw hwC) ∘ K := by
    funext z
    exact congrArg (fun d : GramDual => d.comp K)
      (newtonGramDensity_hasFDerivAt hw hwC (K z)).fderiv.symm
  rw [he]
  have hF : HasFDerivAt (fderiv ℝ (newtonGramDensity hw hwC) ∘ K)
      ((trialWeakPhasePair.comp (newtonGramDensityGradientDerivative hw hwC (K x))).comp K) x :=
    HasFDerivAt.comp (G := GramDual) x
      (newtonGramDensity_fderiv_hasFDerivAt hw hwC (K x)) K.hasFDerivAt
  exact HasFDerivAt.comp (G := GramDual) (g := P) (g' := P) x P.hasFDerivAt hF

private theorem gramLocalHessian_apply (K : GramPhase →L[ℝ] GramPhase) (x u v : GramPhase) :
    gramLocalHessian hw hwC K x u v =
      fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC)) (K x) (K u) (K v) := by
  rw [(newtonGramDensity_fderiv_hasFDerivAt hw hwC (K x)).fderiv]
  rfl

def newtonCenterGramDeriv (x : GramPhase) (b : Space3) : GramDual :=
  ‖L.wave b x‖ ^ 2 • gramLocalDeriv hw hwC (L.localize b) x +
    newtonGramDensity hw hwC (L.localize b x) • centerPair (L.wave b) x

def newtonCenterGramHessian (x : GramPhase) (b : Space3) : GramPhase →L[ℝ] GramDual :=
  (‖L.wave b x‖ ^ 2 • gramLocalHessian hw hwC (L.localize b) x +
    (centerPair (L.wave b) x).smulRight (gramLocalDeriv hw hwC (L.localize b) x)) +
  (newtonGramDensity hw hwC (L.localize b x) • centerPair (L.wave b) +
    (gramLocalDeriv hw hwC (L.localize b) x).smulRight (centerPair (L.wave b) x))

theorem newtonCenterGramIntegrand_hasFDerivAt (x : GramPhase) (b : Space3) :
    HasFDerivAt (fun z => newtonCenterGramIntegrand L hw hwC z b)
      (newtonCenterGramDeriv L hw hwC x b) x :=
  (intensity_hasFDerivAt (L.wave b) x).mul (gramLocal_hasFDerivAt hw hwC (L.localize b) x)

theorem newtonCenterGramDeriv_hasFDerivAt (x : GramPhase) (b : Space3) :
    HasFDerivAt (fun z => newtonCenterGramDeriv L hw hwC z b)
      (newtonCenterGramHessian L hw hwC x b) x :=
  ((intensity_hasFDerivAt (L.wave b) x).smul
    (gramLocalDeriv_hasFDerivAt hw hwC (L.localize b) x)).add
      ((gramLocal_hasFDerivAt hw hwC (L.localize b) x).smul (centerPair (L.wave b)).hasFDerivAt)

theorem newtonCenterGramDeriv_apply (x u : GramPhase) (b : Space3) :
    newtonCenterGramDeriv L hw hwC x b u =
      ‖L.wave b x‖ ^ 2 * trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b x))
        (L.localize b u) +
      newtonGramDensity hw hwC (L.localize b x) * (2 * ⟪L.wave b x, L.wave b u⟫_ℝ) := by
  simp only [newtonCenterGramDeriv, gramLocalDeriv, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, centerPair_apply]

theorem newtonCenterGramHessian_apply (x u v : GramPhase) (b : Space3) :
    newtonCenterGramHessian L hw hwC x b u v =
      ‖L.wave b x‖ ^ 2 * fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC))
        (L.localize b x) (L.localize b u) (L.localize b v) +
      (2 * ⟪L.wave b x, L.wave b u⟫_ℝ) *
        trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b x)) (L.localize b v) +
      newtonGramDensity hw hwC (L.localize b x) * (2 * ⟪L.wave b u, L.wave b v⟫_ℝ) +
      trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b x)) (L.localize b u) *
        (2 * ⟪L.wave b x, L.wave b v⟫_ℝ) := by
  simp only [newtonCenterGramHessian, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, gramLocalHessian_apply, gramLocalDeriv,
    ContinuousLinearMap.comp_apply, centerPair_apply]
  ring

end QG.Scalar.Laboratory
