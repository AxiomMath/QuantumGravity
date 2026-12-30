import QG.Scalar.Fields.Newton.Spin.NewtonShellDilation
import QG.Scalar.Fields.Newton.Activation.NewtonJetAlgebra
import QG.Scalar.Scattering.RadialRegistration

/-! A uniform expansion of one physical Wick row on a near annulus. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Real scalar read from a Wick symbol after pulling back to the shell. -/
def newtonShellValue (t : {g : Amp // Amplitude g} → ℂ) (L r : ℝ) (f : Amp) : ℝ :=
  if h : Amplitude (newtonShellLabel f L r) then (t ⟨_,h⟩).re else 0

/-- The stage price is chosen before the two scales. Both the value
and the first variation see the physical rescaling of the same label. -/
def NewtonWickJet (c : Constants) (j : ℕ) (a : ℝ)
    (T : ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : {g : Amp // Amplitude g} → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → ∀ hr : 1 ≤ r,
    L ≤ (j+1 : ℝ)*r → r ≤ (j+1 : ℝ)*L →
    ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight 322) f) ≤ j+1 →
      let e := normAmp (toEnergy c f)^2
      c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
      let x := RadialRegistration.base c
      let P := x.F.energy.P (Iic (c.mass*(4*a*r)))
      NewtonSignedJet completedSectors c L f (P * carry (x.F.scaling r) (T r hr) * P)
        (newtonShellValue t L r) C

end QG.Scalar.Fields
