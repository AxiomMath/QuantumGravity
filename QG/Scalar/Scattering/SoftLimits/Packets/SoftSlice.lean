import QG.Scalar.Scattering.Shifts.SoftShiftImage
import QG.Scalar.Scattering.Radial.RadialTimedActiveEntry

/-! Two active labels with a fixed, unscaled invariant momentum in
the last slot. Its free scalar and Jacobian are kept separate from
the active pair. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

def softSlice (u : Sector 3) (k : Shell 1) (j : Spins 1) : Sector 2 :=
  fun q i => u (Fin.append q k) (Fin.append i j)

def softSliceWeight (c : Constants) (a t : ℝ) (k : Shell 1) : ℂ :=
  forward c.hbar t (total (a^6 • k)).1 *
    ((Real.sqrt 3 / (3 * a^6 * jac c (a^6 • k)) : ℝ) : ℂ)

def softSliceCut (a : ℝ) (Q : Set (Shell 2)) : Set (Shell 2) :=
  {p | a⁻¹ • p ∈ Q}

def softSliceTimed (c : Constants) (a t : ℝ) (u : Sector 2) : Sector 2 :=
  labTimedSector (t / c.hbar) (rescalePacket a (symmetrize u))

end QG.Scalar.Scattering
