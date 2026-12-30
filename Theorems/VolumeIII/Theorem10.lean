import QG.Scalar.Measurements.Stations.Theorem10

namespace QG.Theorems

open ScalarModel

/-- Theorem 10 (Volume III, `sp:III:pilot`). A pilot on the boundary network recovers the
geometric parameters and controls the marked data and interior derivatives, with conversion
for every allowed nearby value of G. -/
theorem theorem10 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.Pilot w e S :=
  Scalar.Measurements.Stations.theorem10 c

end QG.Theorems
