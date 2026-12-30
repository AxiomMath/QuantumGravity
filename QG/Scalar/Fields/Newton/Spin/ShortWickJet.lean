import QG.Scalar.Fields.Newton.Spin.NewtonWickJet
import QG.Scalar.Fields.Newton.Activation.ShortJets

/-! A short expansion of a physical Wick row at each requested joint order. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A common stage price pays all short estimates through the requested
joint order on the near annulus. -/
def ShortWickJet (q : ℕ) (c : Constants) (j : ℕ) (a : ℝ)
    (T : ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : {g : Amp // Amplitude g} → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → ∀ hr : 1 ≤ r,
    L ≤ (j+1 : ℝ)*r → r ≤ (j+1 : ℝ)*L →
    ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j+1 →
      let e := normAmp (toEnergy c f)^2
      c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
      let x := RadialRegistration.base c
      let P := x.F.energy.P (Iic (c.mass*(4*a*r)))
      ShortJets q completedSectors c L f (P * carry (x.F.scaling r) (T r hr) * P)
        (newtonShellValue t L r) C

end QG.Scalar.Fields
