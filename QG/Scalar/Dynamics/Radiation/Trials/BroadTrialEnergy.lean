import QG.Scalar.Fields.Newton.Evolution.HighLiveShell

/-! The fitted scalar at a closing observation in energy coordinates. -/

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

/-- Include the same signed row at each physical dyad, with the two
copies, both exterior masks and the mass partition from the trial.
At positive energy the sum agrees locally with a fixed finite sum. -/
def broadTrialEnergy (l : ℝ) (y : Amp) : ℝ :=
  normAmp y^2 + ∑' i, newtonSignedValue S.design trial.stages (toAmp c y) l i

end QG.Scalar.Dynamics.Radiation
