import QG.Recognition.Criterion

namespace QG.Theorems

/-- Theorem 1 (Volume I, `sp:I:recognition`). Four kernel tests characterize the continuum
limit. The identifications can be chosen onto. Equality of the labelled Gram kernels gives
a unique intertwiner, also for translations when the extended kernels agree. -/
theorem theorem1 :
    ScalarModel.Criterion :=
  Recognition.criterion

end QG.Theorems
