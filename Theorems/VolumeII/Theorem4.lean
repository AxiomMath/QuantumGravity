import QG.Scalar.Dynamics.Radiation.RegisteredRadiation

namespace QG.Theorems

open ScalarModel

/-- Theorem 4 (Volume II, `sp:II:return`). Radiation after cancellation of the free wave.
The count scale separates the many-quantum and finite-count laws, with a rare-event
estimate for scalar lists. -/
theorem theorem4 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x), Canonical.Radiation w e :=
  Scalar.Dynamics.Radiation.theorem4 c

end QG.Theorems
