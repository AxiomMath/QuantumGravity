import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

/-! Physical phase derivatives of the two quadratic removal factors. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private realMultiplier realMultiplier_symmetric from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private strongFree strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxHeartbeats 900000

private abbrev GramPhase := ↥freeSpace

variable {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

private def gramWeight (z : GramPhase) : ℝ :=
  (2 : ℝ)⁻¹ * trialWeakPhasePair (realMultiplier hw hwC z) z

private theorem gramWeight_hasFDerivAt (z : GramPhase) :
    HasFDerivAt (gramWeight hw hwC) (trialWeakPhasePair (realMultiplier hw hwC z)) z := by
  let A := realMultiplier hw hwC
  let B := trialWeakPhasePair.comp A
  have hd := (B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul ((2 : ℝ)⁻¹)
  have he : (2 : ℝ)⁻¹ • (B z ∘L ContinuousLinearMap.id ℝ GramPhase + B.flip (id z)) =
      trialWeakPhasePair (A z) := by
    ext u
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, id_eq, B]
    rw [show trialWeakPhasePair (A u) z = trialWeakPhasePair (A z) u from
      realMultiplier_symmetric hw hwC u z]
    ring
  have hfun : gramWeight hw hwC = fun u => (2 : ℝ)⁻¹ * B u (id u) := rfl
  rw [hfun]
  simpa only [he] using hd

/-- The product of the unweighted and weighted local quadratic energies. -/
def newtonGramDensity (z : GramPhase) : ℝ :=
  strongFree z * gramWeight hw hwC z

def newtonGramDensityGradient (z : GramPhase) : GramPhase :=
  strongFree z • realMultiplier hw hwC z + gramWeight hw hwC z • z

set_option backward.isDefEq.respectTransparency false in
theorem newtonGramDensity_hasFDerivAt (z : GramPhase) :
    HasFDerivAt (newtonGramDensity hw hwC) (trialWeakPhasePair (newtonGramDensityGradient hw hwC z)) z := by
  have h := (strongFree_hasFDerivAt z).mul (gramWeight_hasFDerivAt hw hwC z)
  have hmap : strongFree z • trialWeakPhasePair (realMultiplier hw hwC z) +
      gramWeight hw hwC z • trialWeakPhasePair z =
      trialWeakPhasePair (newtonGramDensityGradient hw hwC z) := by
    rw [newtonGramDensityGradient, map_add, map_smul, map_smul]
  rw [← hmap]
  exact h

/-- The strong derivative of the physical gradient, with both product rules explicit. -/
def newtonGramDensityGradientDerivative (z : GramPhase) : GramPhase →L[ℝ] GramPhase :=
  (strongFree z • realMultiplier hw hwC + (trialWeakPhasePair z).smulRight (realMultiplier hw hwC z)) +
    (gramWeight hw hwC z • ContinuousLinearMap.id ℝ GramPhase +
      (trialWeakPhasePair (realMultiplier hw hwC z)).smulRight z)

set_option backward.isDefEq.respectTransparency false in
theorem newtonGramDensityGradient_hasFDerivAt (z : GramPhase) :
    HasFDerivAt (newtonGramDensityGradient hw hwC) (newtonGramDensityGradientDerivative hw hwC z) z := by
  exact ((strongFree_hasFDerivAt z).smul (realMultiplier hw hwC).hasFDerivAt).add
    ((gramWeight_hasFDerivAt hw hwC z).smul (hasFDerivAt_id z))

theorem newtonGramDensity_fderiv_hasFDerivAt (z : GramPhase) :
    HasFDerivAt (fderiv ℝ (newtonGramDensity hw hwC))
      (trialWeakPhasePair.comp (newtonGramDensityGradientDerivative hw hwC z)) z := by
  have hf : fderiv ℝ (newtonGramDensity hw hwC) =
      trialWeakPhasePair ∘ newtonGramDensityGradient hw hwC :=
    funext fun x => (newtonGramDensity_hasFDerivAt hw hwC x).fderiv
  have hp : HasFDerivAt (trialWeakPhasePair : GramPhase → (GramPhase →L[ℝ] ℝ))
      trialWeakPhasePair (newtonGramDensityGradient hw hwC z) := ContinuousLinearMap.hasFDerivAt _
  rw [hf]
  exact HasFDerivAt.comp (G := GramPhase →L[ℝ] ℝ) (g := trialWeakPhasePair)
    (g' := trialWeakPhasePair) z hp (newtonGramDensityGradient_hasFDerivAt hw hwC z)

theorem newtonGramDensity_hessian (z u v : GramPhase) :
    fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC)) z u v =
      strongFree z * trialWeakPhasePair (realMultiplier hw hwC u) v +
      trialWeakPhasePair z u * trialWeakPhasePair (realMultiplier hw hwC z) v +
      trialWeakPhasePair (realMultiplier hw hwC z) u * trialWeakPhasePair z v +
      gramWeight hw hwC z * trialWeakPhasePair u v := by
  rw [(newtonGramDensity_fderiv_hasFDerivAt hw hwC z).fderiv]
  simp only [newtonGramDensityGradientDerivative, ContinuousLinearMap.comp_apply, add_apply,
    map_add, map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  ring

end QG.Scalar.Laboratory
