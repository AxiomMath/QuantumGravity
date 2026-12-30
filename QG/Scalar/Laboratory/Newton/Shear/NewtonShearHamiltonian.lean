import QG.Scalar.Laboratory.Newton.Shear.NewtonConfigurationVelocity
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearDual
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearExchange
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearFrequency

/-! Symplecticity of the forward physical shear on the domain of
the unbounded Hamiltonian velocity. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open private trialEinsteinStrongAdjointRiesz trialRotatePhase trialRotatePhase_apply
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The real adjoint in the inverse derivative has the free frequency
on its output. Transfer that multiplier onto the gradient leg separately
in the two contractions of the conserving plane. -/
theorem newton_shear_hamiltonian (c : Constants) (y : Amp) {g : Amp}
    (hg : X 2 g) (hv : X 2 (vectorField g)) :
    let p := coordinates 2 y
    let q := coordinates 2 g
    let v := coordinates 2 (vectorField g)
    ∃ G : Amp, X 2 G ∧ coordinates 2 G = q - trialEinsteinStrongAdjoint c p q ∧
      X 2 (vectorField G) ∧ coordinates 2 (vectorField G) =
        v + trialEinsteinStrongShear c v p + trialEinsteinStrongShear c p v := by
  intro p q v
  let U := trialStrongWhiteInput
  let R := trialEinsteinStrongAdjointRiesz c p q
  let B := trialEinsteinStrongRiesz c
  let W := B (U v) (U p) + B (U p) (U v)
  have hω : frameRep (U v) =ᵐ[volume]
      weightedAmp (frameRep (U (trialRotatePhase q))) (fun k => -‖k‖) := by
    rw [trialRotatePhase_apply hg]
    exact (newton_shear_frequency hg hv).1
  have hW : frameRep W =ᵐ[volume] weightedAmp (frameRep R) (fun k => -‖k‖) := by
    apply newton_shear_dual
    intro w w' hw
    have h₁ := newton_shear_exchange_left c (U p) _ w _ w' hω hw
    have h₂ := newton_shear_exchange_right c (U p) _ w _ w' hω hw
    change ⟪trialEinsteinAdjointRiesz c (Equiv.swap 1 2) (U p) (U (trialRotatePhase q)) +
      trialEinsteinAdjointRiesz c (Equiv.swap 0 2) (U (trialRotatePhase q)) (U p),w'⟫_ℝ =
      ⟪B (U v) (U p) + B (U p) (U v),w⟫_ℝ
    rw [inner_add_left,inner_add_left,h₁,h₂,add_comm]
  obtain ⟨hR,hRcoord,_⟩ := trialEinsteinStrongAdjoint_physical c (z := y) hg hg
  obtain ⟨hG,hGcoord⟩ := trialShearCoordinates_sub hg hR
  obtain ⟨hV,hVcoord⟩ := newton_configuration_velocity hg hv hW
  refine ⟨g - Complex.I • trialEnergyConfiguration R,hG,?_,hV,?_⟩
  · rw [hGcoord,hRcoord]
  · rw [hVcoord,show W = _ + _ from rfl,map_add,← add_assoc]
    rfl

end QG.Scalar.Laboratory
