import QG.Scalar.Fields.Newton.Cubic.NewtonCubicFirst

/-! Scaled centre velocity obtained from the two copies of the
occupation multiplier and the cubic at the same meeting radius. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering

set_option autoImplicit false

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ : ℝ) (j : ℕ)

/-- One shell's contribution to the derivative of the scaled centre. -/
def newtonCubicDrift (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) : Amp :=
  let t := (w.J i)^32 / r (w.d+i)
  let ψ := newtonColourAffineFactor δ (w.J i)
  let x := newtonProfileCentre c L (r j) t f
  let α := newtonCubicScalar C w i L f / L^2
  let a := Complex.I • weightAmp (newtonChargeWeight c L (r j) t) f
  newtonCubicDirection c L (ψ x) α (deriv ψ x) a (newtonCubicVelocity C w i hL hf)

/-- One vector field for all the incident vectors at the chosen meeting. -/
def newtonCubicSpeed (s : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) : Amp :=
  ∑ i ∈ s, newtonCubicDrift C w δ j i hL hf

end QG.Scalar.Fields
