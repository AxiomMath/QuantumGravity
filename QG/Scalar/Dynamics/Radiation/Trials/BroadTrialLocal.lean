import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient

/-! Local bounds on the physical scalar near a signed orbit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- A neighbourhood in finitely many of the smooth amplitude norms. -/
structure BroadLabelBall (p : ℕ) (ρ : ℝ) (f z : Amp) : Prop where
  valid : Amplitude z
  weighted : ∀ m, Amplitude (weightAmp (labelWeight m) z)
  small : ∀ m ≤ p, ‖ampLp (weightAmp (labelWeight m) z) -
    ampLp (weightAmp (labelWeight m) f)‖ ≤ ρ

/-- Existence and a fixed absolute gradient bound throughout a local
neighbourhood suffice for differentiating a classical segment. -/
def BroadTrialLocal (c : Constants) (H : Amp → ℝ) (f : Amp) : Prop :=
  ∃ p : ℕ, ∃ ρ > (0:ℝ), ∀ z, BroadLabelBall p ρ f z → ∃ g,
    BroadTrialGradient c H (toEnergy c z) g ∧ xNorm 0 g ≤ 1

end QG.Scalar.Dynamics.Radiation
