import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourArc

/-! The signed Hamiltonian equations in the laboratory amplitude coordinates.
The label derivative includes the free rotation. The derivative of the
interaction is taken before multiplying its symbol by the scale. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Velocity of the label in the moving frame. -/
def highVelocity (c : Constants) (l : ℝ) (y D : Amp) : Amp :=
  ((-1/c.hbar)*l) • (Complex.I • weightAmp (fun k => c.hbar*‖k‖) (toAmp c y) + D)

/-- Scalar term before subtracting the phase of the Weyl displacement. -/
def highAction (c : Constants) (l : ℝ) (y : Amp) (a : ℝ) : ℝ :=
  (-1/c.hbar) * (l^2 * (xNorm 0 y^2 + a))

/-- Outgoing quadratic error in the coordinates before the displacement. -/
def highJetError (c : Constants) (l : ℝ) (y : Amp) (T : Op completedHilbert)
    (a : ℝ) (B Q : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1)))
    (v : movingEnergyCore (completedSectors.jointEnergy c.hbar 1)) : completedHilbert.E :=
  let V : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c y)
  let e : ℂ := (l⁻¹ : ℝ)
  let A := (a:ℂ) • (1 : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))) +
    e • B + e^2 • Q
  (l:ℂ)^2 • (V.symm (T (V v.val)) - (A v).val)

end QG.Scalar.Fields
