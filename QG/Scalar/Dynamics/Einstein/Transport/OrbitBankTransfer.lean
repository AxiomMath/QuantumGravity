import QG.Scalar.Dynamics.Einstein.Transport.OrbitBankAgreement
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitScreen

/-! Transport the solution and its screen-based motion across a change of delays. -/

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {A : CollisionData} {S S' : RadialRegistration.Selection c A}
    {b : ℕ → ℕ} {w : ℕ → ℝ} {C : ℝ}
    {trial : ChosenTrial S.fit completedSectors b w C}
    {trial' : ChosenTrial S'.fit completedSectors b w C}

/-- The delayed trial uses the same curve, date and gradient on the signed arc. -/
theorem OrbitBankAgreement.arc {L : ℝ} {hL : 0 < L} {B : Finset ℕ} {x : Amp}
    {τ : ℝ} {y z : ℝ → Amp} {grad : Amp → Amp}
    (h : OrbitBankAgreement S trial S' trial') (p : HighSolvedArc S trial hL B x τ y z grad) :
    HighSolvedArc S' trial' hL B x τ y z grad := by
  have hBank : highBank S' trial' hL B = highBank S trial hL B := by
    unfold highBank
    rw [h.row hL]
  refine
    { price := ?_
      invariant := ?_
      value := ?_
      initial := p.initial
      smooth := p.smooth
      norms := p.norms
      gradient := ?_
      solution := p.solution
      start := p.start
      agree := p.agree
      dates := p.dates
      labels := p.labels
      weighted := p.weighted
      continuous := p.continuous
      small := ?_
      collar := p.collar
      conserved := ?_
      equation := ?_ }
  · simpa only [hBank, h.scale] using p.price
  · simpa only [hBank] using p.invariant
  · intro f hf hEnergy
    simpa only [hBank, h.signed] using p.value hf hEnergy
  · simpa only [hBank] using p.gradient
  · simpa only [h.scale] using p.small
  · simpa only [h.signed] using p.conserved
  · simpa only [h.signed] using p.equation

/-- A screen for the delayed trial implements the reference symbol with the same endpoint tangent. -/
theorem OrbitBankAgreement.motion {H : Shear c} {L : ℕ → ℝ} {hl : ∀ n, 0 < L n}
    {B : ℕ → Finset ℕ} {T : ℝ} {y z : ℕ → ℝ → Amp} {u v : Amp} {t : ℝ}
    (h : OrbitBankAgreement S trial S' trial')
    (p : OrbitUnitMotion S trial H hl B T y z u v t) :
    OrbitUnitMotion S' trial' H hl B T y z u v t := by
  refine ⟨p.orders, ?_⟩
  intro s a W hs ha hy hScreen
  obtain ⟨Q, V, hSecond, hFlow⟩ := hScreen
  exact p.exit hs ha hy ⟨Q, V, by simpa only [h.signed] using hSecond, hFlow⟩

end QG.Scalar.Dynamics.Einstein
