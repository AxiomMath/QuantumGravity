import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingIncrement

/-! The ordinary free graphs on the physical comoving cut, normalized at energy radius R as
in `sp:II:small-columns`. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

def ComovingGraph {c : Constants} (x : Realized c) (L R : ℝ) (m : ℕ) (M : ℝ)
    (u : x.H.E) : Prop :=
  0 ≤ M ∧ ∀ j : ℕ, j ≤ m →
    x.F.energy.graphBound j ((cutEntry x L).symm u) (R^j * M)

end QG.Scalar.Fields
