import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! The detector neighbourhood is centred at the uncorrected
energy input. The two position tests use the actual fitted label. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The neighbourhood is chosen before any bound on the higher
norms of a terminal approximation. The joint ball, coherent mean
and energy apply to the corrected label at the running scale. -/
def NewtonHitFitted {c : Constants} (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (D : Bool → NewtonLocalGroup c) (A : Shear c) : Prop :=
  ∀ y : Amp, X 2 y → 0 < normAmp y →
    ∃ η > (0 : ℝ), ∀ {U b R : ℝ}, 0 < U → 0 < b → 1 ≤ R →
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {f : Amp}, Amplitude f → X 2 (toEnergy c f) →
      xNorm 2 (toEnergy c f - y) ≤ η →
      let F := responseLargeKickCenterLabel A hL f
      Amplitude F → (∀ j, Amplitude (weightAmp (labelWeight j) F)) →
      Amplitude (toEnergy c F) →
      normAmp (weightAmp (labelWeight 65) F) ≤ R * L^(1/4:ℝ) →
      (pairAmp F (weightAmp (fun k => c.hbar * ‖k‖ + 1) F)).re + 1 ≤ U →
      b ≤ normAmp (toEnergy c F)^2 → normAmp (toEnergy c F)^2 ≤ U →
      ∀ v : completedHilbert.E, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      NewtonRayPosition c s visible first stage K near D L F v

end QG.Scalar.Laboratory
