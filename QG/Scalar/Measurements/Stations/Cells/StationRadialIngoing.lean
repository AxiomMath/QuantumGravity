import QG.Scalar.Measurements.Stations.Cells.StationRadialInner

/-! The incoming derivative in bounded integration coordinates, including the axis. -/

noncomputable section

open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationRadialIngoing (P : ℝ → ℝ) (T : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let t := p.1
  let x := p.2
  let U := ∫ θ in (0:ℝ)..1, ∫ y in (0:ℝ)..T,
    deriv P (θ*y/(x*(1-θ)+y)) * ((1-θ)*y/(x*(1-θ)+y)) *
      h (t+(x*θ+y),x*(1-θ)+y)
  show ℝ from -(U + ∫ y in (0:ℝ)..T, h (t+y,x+y))/2

end QG.Scalar.Measurements.Stations
