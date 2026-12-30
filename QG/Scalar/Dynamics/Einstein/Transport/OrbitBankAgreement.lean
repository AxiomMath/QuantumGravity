import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc

/-! The delayed upper insertion uses a new physical operator.
Its Hamiltonian row and signed value use only the original windows,
aperture, polynomials and reserve. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The equalities needed to keep a single slab across changes of both
delays. The first row identity holds on the strong phase space. The
second holds at all physical labels used by the implementing screen. -/
structure OrbitBankAgreement {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b w C)
    (S' : RadialRegistration.Selection c A) (trial' : ChosenTrial S'.fit completedSectors b w C) :
    Prop where
  scale : S'.blocks.a = S.blocks.a
  row : ∀ {L : ℝ} (hL : 0 < L),
    highTrialRow S'.design trial'.stages hL = highTrialRow S.design trial.stages hL
  signed : ∀ f L,
    newtonSignedValue S'.design trial'.stages f L = newtonSignedValue S.design trial.stages f L

end QG.Scalar.Dynamics.Einstein
