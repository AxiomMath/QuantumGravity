import QG.Scalar.Laboratory.Newton.Flow.NewtonSelectWord
import QG.Scalar.Dynamics.Radiation.ApertureData
import QG.Scalar.Dynamics.Radiation.TrialSpecialization

/-! The Newton readings on every continuation of the chosen word. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Scalar.Laboratory Scattering
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Radiation.Aperture

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The same cuts, low square and measured tests as in NewtonReadingsOnWord,
on the aperture chosen after the saturation polynomials. -/
def ApertureReadings :
    ∀ {c : Constants} {r₀ limit horizon : ℝ} (_D : RegisteredSlab c r₀ limit horizon)
      {A : CollisionData} {S : RadialRegistration.Selection c A}
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : Aperture.Trial S.fit completedSectors b widths C)
      {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
      {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
      {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
      {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (_word : PhysicalWord S Y motion s first d d' shell), Prop :=
  @(trial_proof% NewtonReadingsOnWord [EinsteinStages ↦ Aperture.Stages, ChosenTrial ↦ Aperture.Trial])

end QG.Scalar.Integration.Marked
