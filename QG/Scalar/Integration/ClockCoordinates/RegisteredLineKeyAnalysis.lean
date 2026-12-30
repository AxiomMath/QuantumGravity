import QG.Canonical.BlackHoles.Launch

/-! The native mass and fraction analysis on a supplied band operator. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null Recognition

set_option autoImplicit false

/-- The canonical two-resolution order with arbitrary clock and fraction spectra
and a supplied input operator. -/
def lineAnalyse {H : Hilbert} (s : Schedule) (j : ℕ) (C : Spectrum H)
    (P : Op H) (Z : ℝ → Spectrum H) (b z : ℝ) : Op H :=
  let U := C.bounded (forward 1 (uStar s b))
  U.adjoint * (Z b).bounded (fun e => ↑(folded (s.ζ j) e z)) *
    U * C.bounded (fun e => ↑(tent ((e - b) / BH.weight s j))) * P

end QG.Scalar.Integration.RegisteredClockBlocks
