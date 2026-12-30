import QG.ScalarModel.Observables

/-! Volume V · Transport every square of the logical density by the same isometry. The
total-energy law may be signed in price. -/

noncomputable section
open MeasureTheory
namespace QG.Canonical.LogicalStock
open ScalarModel

variable {H K : Hilbert}

def enter (V : Iso H K) (ρ : Density H.E) : Density K.E where
  vec j := V (ρ.vec j)
  trace_one := by simpa only [LinearIsometry.norm_map] using ρ.trace_one

def law (D : Spectrum H) (ρ : Density H.E) : Measure ℝ :=
  Measure.sum fun j => D.law (ρ.vec j)

end QG.Canonical.LogicalStock
