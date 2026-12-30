import QG.Scalar.Measurements.Laboratory.RealizedLaboratory

namespace QG.Theorems

open ScalarModel

/-- Theorem 6 (Volume III, `sp:III:device`). Timelike communication in a gravitating
laboratory, with transmission when enabled and coherent return when disabled. -/
theorem theorem6 (c : Constants) :
    ∃ (x : Realized c) (w : Field x), Canonical.Laboratory w :=
  Scalar.Measurements.Laboratory.theorem6 c

end QG.Theorems
