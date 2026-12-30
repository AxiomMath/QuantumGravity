import QG.Scalar.Dynamics.Einstein.RegisteredEinstein

namespace QG.Theorems

open ScalarModel

/-- Theorem 3 (Volume II, `sp:II:motion`). Einstein evolution and quantum fluctuations
along regular histories, with relative energy, response, geometric reconstruction, stress
and causal phase tests. -/
theorem theorem3 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.EinsteinLimit w e S :=
  Scalar.Dynamics.Einstein.theorem3 c

end QG.Theorems
