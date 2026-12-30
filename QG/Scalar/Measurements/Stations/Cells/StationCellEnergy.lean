import Mathlib.Analysis.Calculus.Deriv.Support
import QG.Scalar.Measurements.Stations.Cells.StationCellScale

/-! Derivative energy and vanishing cross terms for placed station cells. -/

open Function MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationCellScale_deriv from QG.Scalar.Measurements.Stations.Cells.StationCellScale

/-- Placing a cell of positive width inside the integration interval scales
its squared derivative energy by the reciprocal width. -/
theorem stationCellScale_energy {y w B : ℝ} (hw : 0 < w)
    (hl : 0 < y - w / 3) (hr : y + w / 3 < B) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Ioo (-(1 / 3 : ℝ)) (1 / 3)) :
    (∫ t in (0 : ℝ)..B, (deriv (stationCellScale y w u) t) ^ 2) =
      w⁻¹ * ∫ t : ℝ, (deriv u t) ^ 2 := by
  let K (t : ℝ) := (deriv u t) ^ 2
  have hLower : (0 - y) / w < -(1 / 3 : ℝ) := (div_lt_iff₀ hw).2 (by linarith)
  have hUpper : (1 / 3 : ℝ) < (B - y) / w := (lt_div_iff₀ hw).2 (by linarith)
  have hSupport : support K ⊆ Ioc ((0 - y) / w) ((B - y) / w) := by
    intro t ht
    have htDeriv : t ∈ support (deriv u) := fun h => ht (by simp [K, h])
    have htCell := hs (support_deriv_subset htDeriv)
    exact ⟨hLower.trans htCell.1, (htCell.2.trans hUpper).le⟩
  calc
    (∫ t in (0 : ℝ)..B, (deriv (stationCellScale y w u) t) ^ 2) =
        ∫ t in (0 : ℝ)..B, w⁻¹ ^ 2 * K ((t - y) / w) := by
      simp only [stationCellScale_deriv y w _ hu, mul_pow, K]
    _ = w⁻¹ * ∫ t : ℝ, K t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun t => K (t / w)) y,
        intervalIntegral.integral_comp_div K hw.ne', smul_eq_mul, ← mul_assoc,
        show w⁻¹ ^ 2 * w = w⁻¹ by rw [pow_two, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one],
        intervalIntegral.integral_eq_integral_of_support_subset hSupport]

/-- Disjoint topological supports make the derivative and skew cross
integrands vanish pointwise, for every choice of endpoint. -/
theorem stationCell_cross {u v : ℝ → ℝ} (h : Disjoint (tsupport u) (tsupport v)) (B : ℝ) :
    (∫ t in (0 : ℝ)..B, deriv u t * deriv v t) = 0 ∧
    (∫ t in (0 : ℝ)..B, u t * deriv v t - deriv u t * v t) = 0 := by
  have hZero (t : ℝ) : deriv u t * deriv v t = 0 ∧ u t * deriv v t - deriv u t * v t = 0 := by
    by_cases hu : t ∈ tsupport u
    · have hv : t ∉ tsupport v := fun hv => Set.disjoint_left.mp h hu hv
      simp [image_eq_zero_of_notMem_tsupport hv, deriv_of_notMem_tsupport hv]
    · simp [image_eq_zero_of_notMem_tsupport hu, deriv_of_notMem_tsupport hu]
  exact ⟨by simp [(hZero _).1], by simp [(hZero _).2]⟩


end QG.Scalar.Measurements.Stations
