import QG.Scalar.Measurements.Stations.Theorem9

namespace QG.Theorems

open ScalarModel

/-- Theorem 9 (Volume III, `sp:III:boundary`). In the five-station boundary experiment, any
three shares recover the quantum message with vanishing error and any two have
asymptotically vanishing information about it. -/
theorem theorem9 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.Boundary w e S :=
  Scalar.Measurements.Stations.theorem9 c

end QG.Theorems
