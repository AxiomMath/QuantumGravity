import QG.Scalar.Fields.Newton.Evolution.HighInactiveLive

/-! `sp:II:dy:trial-moments`. At each moving date either the fitted energy has the spectral
margin, or the free column misses the active projection. On the second part the first
weighted norm tends to zero. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical
open Scattering.RadialRegistration (before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Use at every positive ε. Off the spectral margin the inactive
graph is available and the labels shrink in the first weighted norm. -/
def HighRadialCover {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (L : ℝ) (y : Amp) (v ε : ℝ) : Prop :=
  ‖L • flux y‖ + 2*L^(9/10:ℝ) ≤ L*xNorm 0 y^2 + L*v ∨
    HighInactiveRows S R₀ ∧
    L*xNorm 0 y^2 - ‖L • flux y‖ ≤ L^(95/100:ℝ) ∧ xNorm 1 y ≤ ε

end QG.Scalar.Fields
