import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub

/-! The polarization of the comoving middle velocity, before taking
any bound on the occupied shells. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Fields Radiation

set_option autoImplicit false

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {L : ℝ}

/-- The two entries are independent labels at the same physical scale. -/
def middlePolar (i : ℕ) (hL : 1 ≤ L)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) : Amp :=
  dilate L⁻¹ (idealColourVelocityPolar completedSectors c (newtonCubicBlock C w i)
    (dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L))
    (dilate_valid (zero_lt_one.trans_le hL) (line_valid hg L)))

def middlePolarSpeed (I : Finset ℕ) (hL : 1 ≤ L)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) : Amp :=
  ∑ i ∈ I, middlePolar C w i hL hf hg

end QG.Scalar.Dynamics.Einstein
