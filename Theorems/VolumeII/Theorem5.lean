import QG.Scalar.Scattering.Theorem5

namespace QG.Theorems

open ScalarModel

/-- Theorem 5 (Volume II, `sp:II:waves`). Particle waves and unitary scattering, including
the exclusive probability for three-graviton production. The pair interaction has a
separate comparison realization. -/
theorem theorem5 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x), Canonical.Scattering w f :=
  Scalar.Scattering.theorem5 c

end QG.Theorems
