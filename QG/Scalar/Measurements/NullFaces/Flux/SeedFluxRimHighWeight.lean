import QG.Canonical.Faces

/-! The background coefficient at the marked rim in a mode of angular value a. -/

noncomputable section

open QG.ScalarModel
open QG.Canonical.Null (Diamond φr φu)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The signed rim coefficient multiplying the skew product of the two
displacement coefficients. -/
def seedFluxRimWeight {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Label} (D : Diamond e b z) (a : ℝ) : ℝ :=
  let r := D.rim
  2 / c.gamma * ((a + 1) * D.k (0,r) - 3 * D.V (0,r) / r) +
    D.V (0,r) * r * (φr D r)^2 / 2 - r^2 * φr D r * φu D r

end QG.Scalar.Laboratory
