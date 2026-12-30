import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! The displaced Taylor column used in the ordered Einstein word.
The cubic coefficient may depend on the scale. It retains all terms of
the cubic reading polynomial beyond the quadratic jet. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert} {J : Spectrum H}

local notation "CoreEnd" => Module.End ℂ (movingEnergyCore J)

/-- Evaluate the ordered coefficients in powers of the reciprocal scale. -/
def newtonJetColumn (L b : ℝ) (U Q R : CoreEnd) : CoreEnd :=
  (b : ℂ) • 1 + ((L⁻¹ : ℝ) : ℂ) • U + ((L⁻¹ : ℝ) : ℂ)^2 • Q + ((L⁻¹ : ℝ) : ℂ)^3 • R

/-- A fixed graph loss per degree lets a left factor act on the
coefficients of the right one. The fourth-order error is in norm.
All bounds have a common price at the selected stage. -/
structure NewtonJetBounds (V : Unitary H H) (T : Op H) (L b : ℝ) (U Q R : CoreEnd)
    (C : ℝ) : Prop where
  op : ‖T‖ ≤ C
  scalar : |b| ≤ C
  linear : ∀ m : ℕ, m + 32 ≤ 320 → movingCoreBound U m (m+32) C
  quadratic : ∀ m : ℕ, m + 64 ≤ 320 → movingCoreBound Q m (m+64) C
  cubic : ∀ m : ℕ, m + 96 ≤ 320 → movingCoreBound R m (m+96) C
  error : ∀ v : movingEnergyCore J,
    ‖T (V v.val) - V (newtonJetColumn L b U Q R v).val‖ ≤
      C * (L⁻¹ ^ 4 * ‖movingCorePower J 128 v‖)

end QG.Scalar.Fields
