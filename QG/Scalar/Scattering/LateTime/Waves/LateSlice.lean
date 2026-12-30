import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry

/-! A physical active packet at fixed invariant spectator momenta.
Both trial columns have the same spectator dilation and free phase. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

variable {r n : ℕ}

def lateSlice (u : Sector (r+n)) (z : Shell n) (j : Spins n) : Sector r :=
  fun q i => u (Fin.append q z) (Fin.append i j)

def lateSliceWeight (c : Constants) (a t : ℝ) (z : Shell n) : ℂ :=
  forward c.hbar t (total (a • z)).1 * ((a⁻¹ ^ n / jac c (a • z) : ℝ) : ℂ)

def lateTimed (c : Constants) (a t : ℝ) (u : Sector r) : Sector r :=
  labTimedSector (t / c.hbar) (rescalePacket a u)

end QG.Scalar.Scattering
