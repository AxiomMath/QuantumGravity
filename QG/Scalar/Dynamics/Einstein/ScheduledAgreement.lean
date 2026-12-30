import QG.Scalar.Dynamics.Radiation.ApertureData
import QG.Scalar.Dynamics.Radiation.ClosingListApertureValues

/-! The phase interaction and its signed values before both upper delays. -/

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel Boson Scattering Radiation.Aperture

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The equalities needed to keep a single slab across changes of both
delays. The first row identity holds on the strong phase space. The
second holds at all physical labels used by the implementing screen. -/
structure Agreement {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ} (trial : Trial S.fit completedSectors b w C)
    (S' : RadialRegistration.Selection c A) (trial' : Trial S'.fit completedSectors b w C) :
    Prop where
  scale : S'.blocks.a = S.blocks.a
  row : ∀ {L : ℝ} (hL : 0 < L),
    trialRow S'.design trial'.stages hL = trialRow S.design trial.stages hL
  signed : ∀ f L,
    signedValue S'.design trial'.stages f L = signedValue S.design trial.stages f L

end QG.Scalar.Dynamics.Einstein.Scheduled
