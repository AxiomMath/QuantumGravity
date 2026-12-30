import QG.Scalar.Laboratory.Theorem7

namespace QG.Theorems

open ScalarModel

/-- Theorem 7 (Volume III, `sp:III:gate`). A gravitational phase entangles two path qubits
in the calibrated limit. The store is chosen before the allowed momentum and timing errors.
-/
theorem theorem7 (c : Constants) :
    ∃ (x : Realized c) (w : Field x), Canonical.Entanglement w c.G :=
  Scalar.Laboratory.theorem7 c

end QG.Theorems
