import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizedBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! The energy factor and exact bias in the localized Einstein density,
and their first two phase derivatives. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt weakPair_symmetric
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg weakNorm_physical weakPair_abs weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

private def remainderCut (c : Constants) (N : ℕ) : E → ℝ :=
  trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2)

private def remainderGrad (c : Constants) (N : ℕ) : E → E :=
  trialTaylorCutoff (trialEinsteinPhysicalGradient c).gradient (N + 1)

def trialEinsteinDensity (c : Constants) (N : ℕ) (β : ℝ) (z : E) : ℝ :=
  strongFree z * (remainderCut c N z + β * strongFree z)

def trialEinsteinDensityGradient (c : Constants) (N : ℕ) (β : ℝ) (z : E) : E :=
  strongFree z • remainderGrad c N z + (remainderCut c N z + (2 * β) * strongFree z) • z

private theorem remainderCut_fderiv (c : Constants) (N : ℕ) (z : E) :
    fderiv ℝ (remainderCut c N) z = trialWeakPhasePair (remainderGrad c N z) :=
  trialEinsteinTaylorCutoff_gradient (trialEinsteinPhysicalGradient c) (N + 1) z

private theorem remainderGrad_hasFDerivAt (c : Constants) (N : ℕ) (z : E) :
    HasFDerivAt (remainderGrad c N)
      (trialTaylorCutoff (fderiv ℝ (trialEinsteinPhysicalGradient c).gradient) N z) z := by
  rw [← trialTaylorCutoff_fderiv_succ (trialEinsteinPhysicalGradient c).analytic]
  exact (trialTaylorCutoff_analytic _ _ _).differentiableAt.hasFDerivAt

private theorem strongFree_weakNorm (z : E) : strongFree z = weakNorm z ^ 2 := by
  let q := weakHilbert z
  show trialFreeColumnEnergy (trialDeweightCoordinates (z : Phase)) = ‖q‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem trialEinsteinDensity_physical (c : Constants) (N : ℕ) (a R : ℝ) (j : ℕ)
    {y : Amp} (hy : X 2 y)
    (hs : ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R → y k = 0) :
    trialEinsteinDensity c N (trialOrderedStageBeta a j) (trialStrongPoint hy) =
      trialEinsteinBiasedTaylorDensity c R a j (N + 2) y := by
  rw [trialEinsteinDensity, strongFree_weakNorm, weakNorm_physical hy, remainderCut,
    trialEinsteinTaylorCutoff_physical_eq c R _ hy hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem trialEinsteinDensity_hasFDerivAt (c : Constants) (N : ℕ) (β : ℝ) (z : E) :
    HasFDerivAt (trialEinsteinDensity c N β)
      (trialWeakPhasePair (trialEinsteinDensityGradient c N β z)) z := by
  have hE := strongFree_hasFDerivAt z
  have hR : HasFDerivAt (remainderCut c N) (trialWeakPhasePair (remainderGrad c N z)) z := by
    rw [← remainderCut_fderiv]
    exact (trialTaylorCutoff_analytic _ _ _).differentiableAt.hasFDerivAt
  have h := hE.mul (hR.add (hE.const_mul β))
  have hfun : (strongFree * (remainderCut c N + fun x => β * strongFree x)) =
      trialEinsteinDensity c N β := rfl
  have hmap :
      strongFree z • (trialWeakPhasePair (remainderGrad c N z) + β • trialWeakPhasePair z) +
        (remainderCut c N z + β * strongFree z) • trialWeakPhasePair z =
      trialWeakPhasePair (trialEinsteinDensityGradient c N β z) := by
    ext v : 1
    simp only [trialEinsteinDensityGradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [← hfun, ← hmap]
  exact h

/-- The strong derivative of the physical density gradient. -/
def trialEinsteinDensityGradientDerivative (c : Constants) (N : ℕ) (β : ℝ) (z : E) :
    E →L[ℝ] E :=
  strongFree z • trialTaylorCutoff (fderiv ℝ (trialEinsteinPhysicalGradient c).gradient) N z +
        (trialWeakPhasePair z).smulRight (remainderGrad c N z) +
        ((remainderCut c N z + (2 * β) * strongFree z) • ContinuousLinearMap.id ℝ E +
          (trialWeakPhasePair (remainderGrad c N z) + (2 * β) • trialWeakPhasePair z).smulRight z)

set_option backward.isDefEq.respectTransparency false in
theorem trialEinsteinDensityGradient_hasFDerivAt (c : Constants) (N : ℕ) (β : ℝ) (z : E) :
    HasFDerivAt (trialEinsteinDensityGradient c N β)
      (trialEinsteinDensityGradientDerivative c N β z) z := by
  have hE := strongFree_hasFDerivAt z
  have hA := remainderGrad_hasFDerivAt c N z
  have hR : HasFDerivAt (remainderCut c N) (trialWeakPhasePair (remainderGrad c N z)) z := by
    rw [← remainderCut_fderiv]
    exact (trialTaylorCutoff_analytic _ _ _).differentiableAt.hasFDerivAt
  have hG := (hE.smul hA).add ((hR.add (hE.const_mul (2 * β))).smul (hasFDerivAt_id z))
  exact hG

theorem trialEinsteinDensity_fderiv_hasFDerivAt (c : Constants) (N : ℕ) (β : ℝ) (z : E) :
    HasFDerivAt (fderiv ℝ (trialEinsteinDensity c N β))
      (trialWeakPhasePair.comp (trialEinsteinDensityGradientDerivative c N β z)) z := by
  have hf : fderiv ℝ (trialEinsteinDensity c N β) =
      trialWeakPhasePair ∘ trialEinsteinDensityGradient c N β :=
    funext fun x => (trialEinsteinDensity_hasFDerivAt c N β x).fderiv
  let L := trialWeakPhasePair
  have hL : HasFDerivAt (L : E → (E →L[ℝ] ℝ)) L (trialEinsteinDensityGradient c N β z) :=
    ContinuousLinearMap.hasFDerivAt _
  rw [hf]
  exact HasFDerivAt.comp (G := E →L[ℝ] ℝ) (g := L) (g' := L) z hL
    (trialEinsteinDensityGradient_hasFDerivAt c N β z)

set_option backward.isDefEq.respectTransparency false in
theorem trialEinsteinDensity_hessian (c : Constants) (N : ℕ) (β : ℝ) (z v w : E) :
    fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β)) z v w =
      strongFree z * fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w +
      trialWeakPhasePair z v * trialWeakPhasePair (remainderGrad c N z) w +
      trialWeakPhasePair z w * trialWeakPhasePair (remainderGrad c N z) v +
      (remainderCut c N z + (2 * β) * strongFree z) * trialWeakPhasePair v w +
      (2 * β) * (trialWeakPhasePair z v * trialWeakPhasePair z w) := by
  rw [(trialEinsteinDensity_fderiv_hasFDerivAt c N β z).fderiv]
  have hR₂ := trialEinsteinTaylorCutoff_hessian (trialEinsteinPhysicalGradient c) N z v w
  change fderiv ℝ (fderiv ℝ (remainderCut c N)) z v w =
    trialWeakPhasePair (trialTaylorCutoff (fderiv ℝ (trialEinsteinPhysicalGradient c).gradient) N z v) w at hR₂
  rw [hR₂]
  simp only [trialEinsteinDensityGradientDerivative, ContinuousLinearMap.comp_apply, add_apply,
    map_add, map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply]
  ring

end QG.Scalar.Scattering
