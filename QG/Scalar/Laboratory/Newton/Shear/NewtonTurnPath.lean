import QG.Scalar.Laboratory.Newton.Flow.NewtonBandWait
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! Signed trajectories at the physical Newton entry and exit.
The same centres enter the two colour products and the middle wait. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The two colour motions run in opposite orders. The bound on the
terminal amplitude is in the ordinary norm. Its smooth energy
coordinate is bounded in the same order throughout the limit. -/
def NewtonTurnPath {c : Constants} (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (D : Bool → NewtonLocalGroup c) (A : Shear c) (a : ℝ) (O : ℕ → Op completedHilbert)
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
      let E := completedSectors.jointEnergy c.hbar 1
      let x := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      let y := responseLargeKickCenterLabel A hL (toAmp c Y)
      NewtonColourPair c s visible stage K H near false b L p ((1+L^θ)^p)
        ((1+L^θ)^p*L^(1/64:ℝ)) x (f 0) ∧
      NewtonDyadMotion c completedSectors a O P ρ L t p M J f .joint ∧
      NewtonColourPair c s visible stage K H near true b L p J (J*L^(1/64:ℝ)) (f t) y ∧
      (∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        NewtonRayPosition c s visible first stage K near D L x v) ∧
      (∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 → E.graphBound 16 v (L^(1/4:ℝ)) →
        NewtonRayPosition c s visible first stage K near D L y v)

end QG.Scalar.Laboratory
