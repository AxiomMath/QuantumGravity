import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! One distance profile before the energy neighbourhood, both
partial rotations and the original, unguarded input columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Uniform position estimates for every load bound on a neighbourhood
of each nonzero energy coordinate. The lower and upper load constants
are fixed only after the neighbourhood has been chosen. -/
def NewtonHitTests (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (D : Bool → NewtonLocalGroup c) : Prop :=
  ∀ y : Amp, Amplitude y → 0 < normAmp y →
    ∃ η > (0 : ℝ), ∀ {A b B R : ℝ}, 0 < A → 0 < b → 0 < B → 1 ≤ R →
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - y) ≤ η →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (toEnergy c f)^2 ≤ B →
      ∀ v : completedHilbert.E, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
      ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      NewtonRayPosition c s visible first stage K near D L f v

end QG.Scalar.Laboratory
