import QG.Scalar.Measurements.Stations.Waves.StationWaveStrip

/-! Strong radial time paths used by the physical switch. -/

open Set Filter MeasureTheory QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Strong time derivatives up to and including the velocity of the last
prescribed jet. The exterior continuation is zero at positive radius.
All the path estimates use the same differentiated fields. -/
structure StationWavePaths (b t r : ℝ) (d : ℕ) (u v : ℝ × ℝ → ℝ) (m : ModeIndex)
    (Y : ℝ × ℝ → ℝ) (F : ℕ → ℝ → ℝ) (U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)) :
    Prop where
  field : StationWaveField b t d (stationWavePotential id u v m) Y F
  continuous : ∀ j ≤ d+1, ContinuousOn (U j) (Ioo t (b-r))
  representative : ∀ j ≤ d+1, ∀ s ∈ Ioo t (b-r),
    ⇑(U j s) =ᵐ[volume] fun x => if 0 < x then stationWaveTime (stationWaveInside b Y) j (s,x) else 0
  derivative : ∀ j < d+1, ∀ s ∈ Ioo t (b-r), HasDerivAt (U j) (U (j+1) s) s
  energy : ∀ j ≤ d, ∀ s ∈ Ioo t (b-r),
    ‖U j s‖^2 + ‖U (j+1) s‖^2 ≤ stationWaveCut b s u m Y j

end QG.Scalar.Measurements.Stations
