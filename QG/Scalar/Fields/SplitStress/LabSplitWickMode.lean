import QG.Scalar.Fields.SplitStress.LabSplitWickPair
import QG.Boson.Removal.Pair

/-! Quadratic measurement kernels before the translation phase.
The flags are true for creation and false for annihilation. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open private phasedPlane from QG.Boson.Removal.Pair

set_option autoImplicit false

/-- Insert the Fourier profile in the deterministic slot of the
physical cubic, retaining both unreflected open momenta. -/
def labSplitWickProfile (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (j : Index) (s : Spins 3) (g : Space3 → ℂ) (p : MomentumPair) : ℂ :=
  labSplitWickPair c K h j s p * g (-p.1 - p.2)

/-- The two remaining legs of the real Wick form in ordinary Fock
coordinates, including the spin-dependent phases from the white frame. -/
def labSplitWickMode (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (j : Index) (s : Spins 3) (g : Space3 → ℂ) (e b : Bool) : MomentumPair → ℂ :=
  phasedPlane e b (s 1) (s 2) (labSplitWickProfile c K h j s g)

/-- The finite probe uses dilation by the reciprocal stage width. -/
def labSplitProbeProfile (R : Smoothing) (n : ℕ) (k : Space3) : ℂ :=
  transform R.u (((n+1 : ℝ)⁻¹) • k)

end QG.Scalar.Fields
