import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedLeg

/-! The two real-field modes on each of the three momentum legs. The
factor multiplying a mode under free motion is fixed by its signed sum. -/

noncomputable section
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

def pulseAngular (c : Constants) : ℂ := ((c.kappa * (2*Real.pi)^(-3/2:ℝ) : ℝ) : ℂ)

def pulseModeFactor (c : Constants) (k : Shell 3) : ℂ :=
  pulseAngular c * ∏ j, (pulseLegScale c (k j) : ℂ)

def pulseModeRate (k : Shell 3) (b : Fin 3 → Bool) : ℝ :=
  ∑ j, pulseLegSign (b j) * ‖k j‖

def pulseModeTensor (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  symmetrizedTrilinear cubicJetDifferential
    (fun j => pulseSignedLeg (momentumRadius k) (k j) (b j) (pulseLegMode f (k j) (b j)))

def pulseModeWhite (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  symmetrizedTrilinear cubicJetDifferential
    (fun j => normalizedLeg (momentumRadius k) (k j) (pulseLegMode f (k j) (b j)))

def pulseModeMixed (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  (∑ i, ∑ j, pulseLegMode f (k 0) (b 0) (tt i j) * ((k 1 i * k 2 j : ℝ) : ℂ)) *
    pulseLegMode f (k 1) (b 1) sc * pulseLegMode f (k 2) (b 2) sc

def pulseEnergyMode (c : Constants) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  pulseModeFactor c k *
    ((momentumRadius k : ℂ)^2 * pulseModeTensor f k b / 36 + pulseModeMixed f k b / 2)

def pulseShearMode (c : Constants) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  pulseModeFactor c k * Complex.I / (momentumRadius k : ℂ) *
    ((momentumRadius k : ℂ)^2 * (∏ j, (pulseLegSign (b j) : ℂ)) * pulseModeWhite f k b / 36 +
      (pulseLegSign (b 0) : ℂ) * pulseModeMixed f k b / 2)

def pulseBracketMode (c : Constants) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) : ℂ :=
  pulseEnergyMode c f k b + Complex.I * pulseModeRate k b * pulseShearMode c f k b

end QG.Scalar.Dynamics.Radiation
