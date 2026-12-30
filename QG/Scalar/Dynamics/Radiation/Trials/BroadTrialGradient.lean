import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialEnergy

/-! Real energy gradient of the fitted signed scalar. -/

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

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The tests include the closing direction and every smooth annular
direction for the linear Stone coefficient. -/
def BroadTrialGradient (c : Constants) (H : Amp → ℝ) (y g : Amp) : Prop :=
  SmoothEnergy g ∧ ∀ v : Amp, Amplitude v → (∀ m, Amplitude (weightAmp (labelWeight m) v)) →
    HasDerivAt (fun r : ℝ => H (y + r • toEnergy c v)) (2 * (pairAmp g (toEnergy c v)).re) 0

/-- The small-ball estimate of `sp:II:dy:fit`, at each fixed order. Both the moving path
and the entire closing segment use this estimate for the same physical energy. -/
def BroadTrialEstimate : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∃ K ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ y g : Amp, SmoothEnergy y → BroadTrialGradient c (broadTrialEnergy S trial l) y g →
      xNorm k y ≤ ε → xNorm m (g - y) ≤ K * xNorm k y^2

end QG.Scalar.Dynamics.Radiation
