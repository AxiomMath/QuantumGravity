import QG.Scalar.Fields.Probes.Moments.ResponseQuadraticTransport
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear

/-! The displacement action of the centered native Wick form on the screen label. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson Recognition QG.Scalar.Fields
open private quadratic_drift_line from QG.Scalar.Fields.Transfers.MovingWickCovariance

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Exact transport by the centered Wick action uses the same signed
screen shear as the physical white contraction. -/
theorem lineWhite_action {c : Constants} {H : Hilbert} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (strength t : ℝ) (u : Amp) (S : Sectors H) (B : WhiteBasis) (x : screenSpace) (v : H.E) :
    let P := signedFreeNativeWickForm A hL strength u
    P.action S B t (S.displacement (frameRep x) v) =
      S.displacement (frameRep (x + (t • physicalWickShear P) x)) (P.action S B t v) := by
  intro P
  have hLin : P.L = 0 := by simp [P, signedFreeNativeWickForm, WickForm.pullback, WickForm.quadraticPart]
  have hScalar : P.r = 0 := rfl
  have hQuadratic (Q : WickForm) (hQ₁ : Q.L = 0) (hQ₂ : Q.r = 0) : Q.quadraticPart = Q := by
    cases Q
    cases hQ₁
    cases hQ₂
    rfl
  have hPart := hQuadratic P hLin hScalar
  have hVel : frameRep ((t • physicalWickShear P) x) =ᵐ[volume]
      (t : ℂ) • P.quadraticVelocity (frameRep x) :=
    (frameRep_smul (t : ℂ) (physicalWickShear P x : RealFrameAmbient)).trans
      ((physicalWickShear_rep P x).const_smul (t : ℂ))
  have hDrift := quadratic_drift_line P (frameRep x) t
  rw [hPart] at hDrift
  have hLabel : P.quadraticShearLabel t (frameRep x) =ᵐ[volume]
      frameRep (x + (t • physicalWickShear P) x) := by
    exact ((EventuallyEq.rfl.add hDrift).trans (EventuallyEq.rfl.add hVel.symm)).trans
      (frameRep_add (x : RealFrameAmbient) (((t • physicalWickShear P) x) : RealFrameAmbient)).symm
  rw [P.quadratic_action_displacement S B hLin hScalar t (screen_valid x),
    S.displacement_congr (P.quadraticShearLabel_valid t (screen_valid x))
      (screen_valid (x + (t • physicalWickShear P) x)) hLabel]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
