import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

/-! Uniqueness of a physical first variation on the strong energy phase. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

set_option autoImplicit false

/-- Recover the physical gradient from the Fréchet derivative. Its
representation is proved on the domain of each Hamiltonian below. -/
def newtonGradient (F : ↥freeSpace → ℝ) (x : ↥freeSpace) : ↥freeSpace :=
  trialWeakPhasePair.toLinearMap.leftInverse (fderiv ℝ F x)

theorem newton_gradient_of_pair {F : ↥freeSpace → ℝ} {x g : ↥freeSpace}
    (h : ∀ v, trialWeakPhasePair g v = fderiv ℝ F x v) : newtonGradient F x = g := by
  have hi : Function.Injective trialWeakPhasePair.toLinearMap := fun _ _ e =>
    trialWeakPhasePair_left_injective fun v => DFunLike.congr_fun e v
  rw [newtonGradient, ← ContinuousLinearMap.ext h]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) g

theorem newton_gradient_eq {F : ↥freeSpace → ℝ} {x g : ↥freeSpace}
    (h : HasFDerivAt F (trialWeakPhasePair g) x) : newtonGradient F x = g :=
  newton_gradient_of_pair fun v => DFunLike.congr_fun h.fderiv.symm v

end QG.Scalar.Laboratory
