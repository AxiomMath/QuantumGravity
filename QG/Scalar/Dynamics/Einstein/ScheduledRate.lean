import QG.Scalar.Dynamics.Einstein.ScheduledStages
import QG.Scalar.Dynamics.Radiation.TrialSpecialization
import QG.Scalar.Fields.Newton.Activation.NewtonRawPrice

noncomputable section

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel Scattering Fields
open QG.Scalar.Dynamics.Radiation.Aperture

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- The rate paid before choosing the windows for the installed aperture. -/
def signedRate : (c : Constants) → (C₀ : ℝ) → (ℕ → ℝ) → ℝ → (ℕ → ℕ) → ℕ → ℝ :=
  @(trial_proof% newtonSignedRate [EinsteinStages ↦ Stages, high_trial_schedule ↦ schedule])

end QG.Scalar.Dynamics.Einstein.Scheduled
