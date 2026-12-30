import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Canonical.BlackHoles.BodyPlacement

/-! Energy in the enlarged shells missed by the smooth centre. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Canonical.BodyPlacement

set_option autoImplicit false

def BroadHighCap {c : Constants} (x : Realized c) (h A : ℝ) (v : x.H.E) : Prop :=
  Supported x v (fun _ k _ =>
    (∑ i, if h < c.hbar * ‖k i‖ then c.hbar * ‖k i‖ else 0) ≤ A)

end QG.Scalar.Dynamics.Radiation
