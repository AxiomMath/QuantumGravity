import QG.Scalar.Dynamics.Radiation.Counting.PulseJetEndpoint

/-! The common laboratory primitive, before taking the prefix limit. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ}

/-- The common impulse drift and full prefix velocity on one laboratory label. -/
def idealPulsePrimitive (_w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (L : ℝ) (M : ℕ) (f : Amp) : Amp :=
  if h : Amplitude (pulseLab L f) then
    idealImpulseDrift A (pulseLab L f) 0 +
      idealColourVelocity S c (pulseContactBlock S B (Finset.range M)) h
  else 0

end QG.Scalar.Dynamics.Radiation
