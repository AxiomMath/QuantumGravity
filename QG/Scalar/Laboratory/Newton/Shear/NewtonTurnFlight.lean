import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnPath

/-! The global data of a fitted Newton wait. The two global motions
meet one middle path at its ends. The local position estimates will
be supplied uniformly after the distances have been set. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Forward and reverse global colours on the same fitted solution.
Choose the compact energy set first. The terminal approximation can
depend on both tolerances and the real dilation parameter. -/
def NewtonTurnFlight {c : Constants} (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (A : Shear c) (a : ℝ) (O : ℕ → Op completedHilbert)
    (z : Label) (target : Amp) (t : ℝ) : Prop :=
  ∃ P : Set Amp, (∀ h ∈ P, Amplitude h ∧ 0 < normAmp h) ∧ IsCompact (ampLp '' P) ∧
    ∀ ρ > (0:ℝ), ∀ η > (0:ℝ), ∃ p ≥ (17:ℝ), ∃ b > (0:ℝ), ∃ Q ≥ (0:ℝ),
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ (f : ℝ → Amp) (Y : Amp) (M : ℝ),
      X 67 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - target) ≤ η ∧
      xNorm 67 Y ≤ Q ∧ normAmp (toAmp c Y) ≤ Q ∧
      0 ≤ M ∧ Real.exp (|t| * M + 1) ≤ L^(1/64:ℝ) ∧
      let θ := 1/(64*p)
      let R := L^(1/(16*p))
      let J := (1+R)^p * Real.exp (|t| * M + 1)
      let x := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      let y := responseLargeKickCenterLabel A hL (toAmp c Y)
      NewtonColourPair c s visible stage K H near false b L p ((1+L^θ)^p)
        ((1+L^θ)^p*L^(1/64:ℝ)) x (f 0) ∧
      NewtonDyadMotion c completedSectors a O P ρ L t p M J f .joint ∧
      NewtonColourPair c s visible stage K H near true b L p J (J*L^(1/64:ℝ)) (f t) y

end QG.Scalar.Laboratory
