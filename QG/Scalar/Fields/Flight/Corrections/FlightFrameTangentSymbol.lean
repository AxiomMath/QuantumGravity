import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficient

/-! Action of the principal logarithm and its first variation
on an arbitrary column of paired quadratures. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {d : ℝ}

variable {ι : Type*}

local notation "Ix" => Bool × ι

def flightFrameTangentSymbol (p q : ι → E → Function3) (t : E) (x : Space3)
    (v : (Ix) → ℂ) (i : Ix) : ℂ :=
  (p i.2 t x : ℂ) * v i + if i.1 then (q i.2 t x : ℂ) * v (false,i.2) else 0

def flightFrameTangentEnd (p q : ι → E → Function3) (t : E) (x : Space3)
    (v : (Ix) → ℂ) (i : Ix) : ℂ :=
  (Real.exp (p i.2 t x) : ℂ) * (v i + if i.1 then (q i.2 t x : ℂ) * v (false,i.2) else 0)

end QG.Scalar.Fields
