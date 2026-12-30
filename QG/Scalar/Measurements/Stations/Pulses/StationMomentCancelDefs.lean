import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {β ι : Type} [Fintype β] [Fintype ι]

/-- Retain the quadrature labels of a single site in their original order. -/
def stationMomentAt (i : ι) (w : List (ι × Bool)) : List Bool :=
  w.filterMap (fun p => if p.1 = i then some p.2 else none)

/-- For each retained factor, the false slot acts before the true slot. -/
def stationMomentSlots (l : List β) (x : β × Bool → ι) (s : β × Bool → Bool)
    (m : β → Bool) : List (ι × Bool) :=
  l.flatMap fun b => if m b then
    [(x (b,false),s (b,false)),(x (b,true),s (b,true))] else []

def stationMomentMean (τ : ι → List Bool → ℂ)
    (x : β × Bool → ι) (s : β × Bool → Bool) (b : β) : ℂ :=
  if x (b,false) = x (b,true) then τ (x (b,false)) [s (b,false), s (b,true)] else 0

def stationMomentCentered (l : List β) (x : β × Bool → ι) (s : β × Bool → Bool)
    (μ : β → ℂ) (τ : ι → List Bool → ℂ) : ℂ :=
  ∑ m : β → Bool, (∏ b, if m b then 1 else -μ b) *
    ∏ i, τ i (stationMomentAt i (stationMomentSlots l x s m))

end QG.Scalar.Measurements.Stations
