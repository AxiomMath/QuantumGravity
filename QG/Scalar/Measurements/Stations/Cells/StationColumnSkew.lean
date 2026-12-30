import Mathlib.Analysis.Calculus.Deriv.Support
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularColumn

/-! Skew pairings of profiles separated into angular and radial factors. -/

open MeasureTheory QG.ScalarModel.Null
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The face skew pairing of two separated columns factors into the angular
coefficient pairing and the signed radial skew integral. -/
theorem stationColumnProfile_skew (u v : ModeIndex → ℝ) (f g : ℝ → ℝ) (B : ℝ) :
    faceSigma B (stationColumnProfile u f) (stationColumnProfile v g) =
      (∑' j, u j * v j) * (-(∫ y in (0 : ℝ)..B, f y * deriv g y - deriv f y * g y)) := by
  have hTerm (j : ModeIndex) :
      (∫ y in (0 : ℝ)..B, stationColumnProfile u f j y * deriv (stationColumnProfile v g j) y -
        deriv (stationColumnProfile u f j) y * stationColumnProfile v g j y) =
        (u j * v j) * (∫ y in (0 : ℝ)..B, f y * deriv g y - deriv f y * g y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    unfold stationColumnProfile
    simp only [deriv_const_mul_field]
    ring
  unfold faceSigma
  simp_rw [hTerm]
  rw [tsum_mul_right, mul_neg]

/-- Separated columns with disjoint radial topological supports have zero
face skew pairing. -/
theorem stationColumnProfile_disjoint (u v : ModeIndex → ℝ) {f g : ℝ → ℝ}
    (h : Disjoint (tsupport f) (tsupport g)) (B : ℝ) :
    faceSigma B (stationColumnProfile u f) (stationColumnProfile v g) = 0 := by
  rw [stationColumnProfile_skew]
  have hZero (y : ℝ) : f y * deriv g y - deriv f y * g y = 0 := by
    by_cases hf : y ∈ tsupport f
    · have hg : y ∉ tsupport g := fun hg => Set.disjoint_left.mp h hf hg
      simp [deriv_of_notMem_tsupport hg, image_eq_zero_of_notMem_tsupport hg]
    · simp [deriv_of_notMem_tsupport hf, image_eq_zero_of_notMem_tsupport hf]
  simp [hZero]


end QG.Scalar.Measurements.Stations
